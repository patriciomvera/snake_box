import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39031 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 720650714149552136) (lf 155653)) (node (lf 87045020344130017658339344) (lf 100065759117336) (lf 999890383721447462) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 981902374967394390) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004101) (lf 94567328596012) (lf 7453205258689818394636) (lf 13490004101)) (node (lf 15503646887) (lf 819740899189112860) (lf 8781650089261079969866) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 963875879145439290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 1130485979237498892) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 131950724382778) (lf 7453376399873705295892) (lf 1204243)) (node (lf 16040468655) (lf 819749694074175532) (lf 16040468655) (lf 16040468655)) (node (lf 15101255881) (lf 1008911876090331200) (lf 15101255881) (lf 15101255881)) (node (lf 3326211) (lf 16845635616) (lf 3326211) (lf 3326211))) (node (node (lf 10805780631) (lf 1035945568885194763) (lf 7453376403172240179226) (lf 10805780631)) (node (lf 11437512784544503480342) (lf 94566456573996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17248821471) (lf 14630469708) (lf 17248821471) (lf 17248821471)) (node (lf 3260721) (lf 1130512370872401982) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8191120055436793167880) (lf 1335431)) (node (lf 1008911880453030032) (lf 963853888912982040) (lf 8781505956480817807402) (lf 1008911880453030032)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 8855464099248444571744) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 42333143932933) (lf 900818890580885556) (lf 104463000387596) (lf 42333143932933)) (node (lf 32438747488291) (lf 900805692481929244) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 119852807847994) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 137998105378828) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 105560230330375) (lf 91269531746326) (lf 1220629)) (node (lf 11216124835161333678096) (lf 1035922479140782124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087627) (lf 8486529200181396406336) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 134701181108260) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 123154631311456) (lf 107762877497376) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 1116991671687921716) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 123152416637004) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 138002266128458) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 702645114081869848) (lf 8191237149027105013768) (lf 4630618117)) (node (lf 55528894275619) (lf 8855401009271242670104) (lf 12751536190) (lf 55528894275619)) (node (lf 127008023060679) (lf 119858981978166) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957436039342) (lf 1080989263351119972) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385031) (lf 98965375664180) (lf 5682272796012252938260) (lf 385031)) (node (lf 26941055082509) (lf 125354795368476) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 1026940568519524410) (lf 16174882961) (lf 16174882961)) (node (lf 2056411) (lf 137998642249748) (lf 2056411) (lf 2056411))) (node (node (lf 702645114753925252) (lf 1105996) (lf 855766399552307222) (lf 702645114753925252)) (node (lf 8855301943827497320592) (lf 900814491930394668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745501) (lf 109959619117128) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 16443064362) (lf 3326231) (lf 3326231))) (node (node (lf 1946329101) (lf 126452293746699) (lf 96768029491236) (lf 1946329101)) (node (lf 106115691372719) (lf 12080218164) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 136353804124246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 5903624711100845686792) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 1116976279800709144) (lf 5903633720499123699724) (lf 188423)) (node (lf 15369281669) (lf 1116976278928293912) (lf 7305793463174249873470) (lf 15369281669)) (node (lf 13490512069) (lf 8412724203990356328502) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 1130491476527284232) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 7453205263087864905748) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 8855464061865049227292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 126450951569466) (lf 14698569923) (lf 14698569923)) (node (lf 17249018097) (lf 1130491477735243802) (lf 17249018097) (lf 17249018097))) (node (node (lf 963853893275631750) (lf 15033524320) (lf 7010510430214329516058) (lf 963853893275631750)) (node (lf 169328347856932) (lf 963864885371519020) (lf 169328347856932) (lf 169328347856932)) (node (lf 105784551419033653416149022) (lf 8486529204579442917448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 1130525564072607792) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 702645113209454616) (lf 96768163708966) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 9150611980239078457396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071983720075411622) (lf 131956697071716) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 8191029983444245594120) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 6272640657369000624136) (lf 286731)) (node (lf 88521223381137) (lf 1116976278525132824) (lf 7453277332776530870314) (lf 88521223381137)) (node (lf 42336097181763) (lf 1116992771199549494) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545429098538) (lf 1080981566769725526) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1138699) (lf 963864884028997639) (lf 7305649320498383061004) (lf 1138699)) (node (lf 11208532105) (lf 900805692213379100) (lf 11208532105) (lf 11208532105)) (node (lf 119860593516682) (lf 105560230330426) (lf 119860593516682) (lf 119860593516682)) (node (lf 2040053) (lf 1130494775330652172) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 9329164346) (lf 999880488116797460) (lf 1812127763)) (node (lf 12819226791) (lf 7896026213243641315372) (lf 12819226791) (lf 12819226791)) (node (lf 14430052505) (lf 125357211287616) (lf 14430052505) (lf 14430052505)) (node (lf 3514795) (lf 1130514567882424352) (lf 3514795) (lf 3514795))) (node (node (lf 10268876937) (lf 1026940571136852058) (lf 8781559990880253329434) (lf 10268876937)) (node (lf 855784546461073558) (lf 7379517383576880857140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2105569) (lf 868428) (lf 2105569) (lf 2105569)) (node (lf 3424565) (lf 1103512763341062206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3187075) (lf 107761266884616) (lf 1597579)) (node (lf 2886000675) (lf 119856968712216) (lf 108863462883376) (lf 2886000675)) (node (lf 56630151028807) (lf 8486403093894271664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833839) (lf 1035951068054077536) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017446539126980612) (lf 12080021515) (lf 9396092940) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 8412616103305648078876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 14362001466) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 1130491477332590612) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 1116998270033264704) (lf 7453250300183650320406) (lf 29139004497941)) (node (lf 12953460911) (lf 105564659515436) (lf 12953460911) (lf 12953460911)) (node (lf 6107521051) (lf 1026926276613275712) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 16443031590) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 1080989263955099748) (lf 130852622024736) (lf 981870491076804746)) (node (lf 12684992669) (lf 8412580087702768582708) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 1080989262411497548) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 134706147213416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 83572212318232) (lf 8781541966586139164680) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 981868290106933272) (lf 122058944790596) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 12214681654) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856913457) (lf 126452293779558) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723245044590002182) (lf 864791193341919286) (lf 675621314945531924) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955221397648) (lf 1117012562409111610) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105589) (lf 1130493676490096662) (lf 2105589) (lf 2105589))) (node (node (lf 810733705035423876) (lf 119856096297036) (lf 909809595080851478) (lf 810733705035423876)) (node (lf 3557187603) (lf 1026915279751970860) (lf 3557187603) (lf 3557187603)) (node (lf 1567305452923486236) (lf 125357748158536) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3195163) (lf 1130511270018580522) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 136348770959466) (lf 111061680865316) (lf 86322065875085)) (node (lf 105565935550638) (lf 119858847760436) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616103) (lf 14630600794) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 7453151213295266594824) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 810733698323546123) (lf 675616916899020812) (lf 1237127)) (node (lf 8412526040113556504708) (lf 8486276978811053899804) (lf 8191246185913173721150) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 8855464076158700388406) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 16442785800) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 105562444922938) (lf 7453232284685629177876) (lf 3288473609)) (node (lf 3288719399) (lf 1035913684658733084) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672326) (lf 8456585274) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248952513) (lf 1130500273828397082) (lf 17248952513) (lf 17248952513))) (node (node (lf 1253401) (lf 15436144742) (lf 7453250302382673575962) (lf 1253401)) (node (lf 103915996881045) (lf 981879283881033772) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195735) (lf 1026930674659786824) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 16845881406) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 8486276976612030644248) (lf 108862791794726) (lf 2080595991)) (node (lf 4765294659) (lf 1080962874132480052) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 131956831289446) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 6125012661583527231496) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7305658325498614562824) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 864774699795087384) (lf 108863060230186) (lf 123708011454621)) (node (lf 125907571876035) (lf 105565330604086) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177901) (lf 1026940568922259546) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 1035922481624170540) (lf 7453232280287582666764) (lf 614411)) (node (lf 11812520100) (lf 1008892084880883740) (lf 11812520100) (lf 11812520100)) (node (lf 42336231399437) (lf 13422362682) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 16845471756) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 12885426187) (lf 7453178242589612261398) (lf 12013707411)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 16711950489) (lf 136352327729216) (lf 16711950489) (lf 16711950489)) (node (lf 3211529) (lf 1130496975964553252) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 119855827992666) (lf 7453223284083444187168) (lf 32437673631771)) (node (lf 1107989974220062870) (lf 8486322028001467220020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859683) (lf 981902372551442508) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 1130534361507938372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 9127657480) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 131951596797976) (lf 7453340386469849055280) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 900819989488533558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 1035953265735155812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 1026919677798285319) (lf 7453340366678639755276) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 1026906483658948636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 15435874362) (lf 14966972615) (lf 14966972615)) (node (lf 1117028512710705334) (lf 16442884116) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86321931657363) (lf 13422362635) (lf 104463671476246) (lf 86321931657363)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 1080969471202246720) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 1103490771497566246) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 125353654730852) (lf 891800694129475616) (lf 18143888236557)) (node (lf 69823350956091) (lf 864790092957876276) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339076) (lf 1117019159478976588) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473729) (lf 5682227753418909384712) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 10201686040) (lf 999873891047030792) (lf 10000375941)) (node (lf 15369281699) (lf 8855464059666025971736) (lf 122059079008326) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 8043744286519220420662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723664432) (lf 131949851967594) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1695889) (lf 12214951990) (lf 7010456383720266088468) (lf 1695889)) (node (lf 103915728511117) (lf 981870487788011548) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 123152416636986) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 16442900502) (lf 2007229) (lf 2007229))) (node (node (lf 47832447000599) (lf 136348502523980) (lf 87971265249306) (lf 47832447000599)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 136352864600136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 134701583761450) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 131950724497520) (lf 7453367401470543560740) (lf 103914654638229)) (node (lf 175926223028272) (lf 12080463924) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 125359358771296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342675) (lf 5682272789415183171592) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852209157) (lf 10470088732) (lf 7010456379322219577356) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 7379508363183486566428) (lf 8781560010671462629438) (lf 10846928735012479320070)) (node (lf 1646729) (lf 1035927978309894198) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 1103490769484300296) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 117657073008698) (lf 107762072190996) (lf 11879456909)) (node (lf 4228243499) (lf 6715425585324827770924) (lf 4228243499) (lf 4228243499)) (node (lf 14967038151) (lf 109964048269376) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 1130512368456482842) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 16107044875) (lf 111061009776666) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 1026915280154820652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008928926708973774) (lf 1035937873914544200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244331) (lf 16443326538) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 774702707247513624) (lf 130853024677926) (lf 6375596055)) (node (lf 5570650179) (lf 1116991672091082804) (lf 5570650179) (lf 5570650179)) (node (lf 62129454243913) (lf 16643981418) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 7231817306008113594376) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 93467615510536) (lf 1335429)) (node (lf 864779649611399312) (lf 8412616101106624823320) (lf 130853293113386) (lf 864779649611399312)) (node (lf 1026930679425286276) (lf 8412580088802280210486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929895) (lf 1080983764853407834) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 1116987274648551468) (lf 765688909446594572) (lf 1663115)) (node (lf 11812503688) (lf 8043645193033766928412) (lf 11812503688) (lf 11812503688)) (node (lf 6375989323) (lf 1080973869248479290) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 1130512367516958732) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1008911878976176192) (lf 720658410730946582) (lf 14161207443)) (node (lf 62125695672337) (lf 11543199788) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354475983000) (lf 963875881829974080) (lf 136354475983000) (lf 136354475983000)) (node (lf 3326217) (lf 1130507971080994852) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 119855828156506) (lf 93469226123296) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 12080070708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 119853881704524) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 138001997692998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 7453340364479616499720) (lf 2483101701)) (node (lf 15235113123) (lf 8265105198911463276568) (lf 107764890763326) (lf 15235113123)) (node (lf 118210990497987) (lf 100062672289846) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507192058031) (lf 1080989262411546724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907278172292) (lf 1080962875944468532) (lf 8191264172823892541452) (lf 774704907278172292)) (node (lf 1417261) (lf 85770363306012) (lf 1417261) (lf 1417261)) (node (lf 16174932169) (lf 1032250) (lf 16174932169) (lf 16174932169)) (node (lf 25233924214) (lf 1130512368053829652) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339658901) (lf 1117002667811340360) (lf 122055857782806) (lf 99516339658901)) (node (lf 12953460881) (lf 8043681230626878980140) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 13422395464) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 137999850209318) (lf 3211543) (lf 3211543))) (node (node (lf 1946378253) (lf 1080990363735162982) (lf 91270471270436) (lf 1946378253)) (node (lf 69823350956063) (lf 8412616116499787612212) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 125358687682646) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 7453115184498247565320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 1035911486239457304) (lf 7010429357724455305228) (lf 13221666949)) (node (lf 11611185285) (lf 1035911485635477528) (lf 13556842570) (lf 11611185285)) (node (lf 40136939708425) (lf 8486484158687564480566) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177905) (lf 1130480481410842632) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 6272613642368306118676) (lf 1695879)) (node (lf 6936768500368374268044) (lf 1008892085552283676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12470404365078690807826) (lf 125351439925306) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1720444884563640414) (lf 1130512368188047382) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 14362001419) (lf 720660609754202138) (lf 100615582834835)) (node (lf 12282388643) (lf 136350985551916) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 8486484168583169130568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 16845766704) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228692) (lf 702645108646051864) (lf 93469628776486) (lf 846764701413228692)) (node (lf 141300197744801) (lf 8486466143189543338036) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 136354475212896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178845) (lf 7010438362724686807048) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205138888510980100) (lf 981870490002604060) (lf 6272613637970259607564) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 8486313007608072929308) (lf 8781560015069509140550) (lf 12282290339)) (node (lf 58829979639883) (lf 1116992771602710582) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 134699302060040) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 125353654517818) (lf 9932963860) (lf 1187977)) (node (lf 7449600047) (lf 8412526040109193527340) (lf 7449600047) (lf 7449600047)) (node (lf 16577650839) (lf 8412616123096857378880) (lf 16577650839) (lf 16577650839)) (node (lf 3252619) (lf 1130534358689366042) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929301) (lf 1106046) (lf 7453340374375221149722) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 1035922479409578028) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610177982670) (lf 9150666034429723279432) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522861) (lf 2056296) (lf 3522861) (lf 3522861))) (node (node (lf 35736342749209) (lf 810731504266543128) (lf 8191246172719034187814) (lf 35736342749209)) (node (lf 15235326147) (lf 12214288438) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 16644030584) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342697) (lf 6125039683181291503624) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 8781370829800298774536) (lf 286725)) (node (lf 87046200935750735069642768) (lf 819738703521300504) (lf 8781650069469870669862) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 1035927976698921014) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860028488) (lf 1035945569153761366) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10268844169) (lf 864785695783780396) (lf 8191075021639542636556) (lf 10268844169)) (node (lf 127005875298467) (lf 100066027552796) (lf 1071967769371410506) (lf 127005875298467)) (node (lf 120410416439491) (lf 981890277923356730) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 1130488178260787212) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 136348502523962) (lf 891794097059708948) (lf 1543675923)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 117660629778496) (lf 16711950551) (lf 16711950551)) (node (lf 3350935) (lf 1130507970812559392) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 1117010364392734806) (lf 8781541976481743814682) (lf 10268893321)) (node (lf 105015642841239) (lf 1080958477025542188) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321377) (lf 15033172044) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 1130514569895690302) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3473785) (lf 8781415865796572561416) (lf 1597575)) (node (lf 1335331) (lf 1026904284635693080) (lf 891806191687614506) (lf 1335331)) (node (lf 43435608825923) (lf 864791192469504054) (lf 43435608825923) (lf 43435608825923)) (node (lf 69826572574799) (lf 9150612004428334268512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 900818890849321012) (lf 108861046964236) (lf 42334217805837)) (node (lf 58827831894059) (lf 109961632350236) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 123151745384506) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 1130534357749841932) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 105562445267008) (lf 7453232285785140805654) (lf 15944596496403)) (node (lf 11879702701) (lf 94565114003500) (lf 11879702701) (lf 11879702701)) (node (lf 6376087579) (lf 1026926275271098432) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 1130534359360454692) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 1080987065200279648) (lf 108862389141536) (lf 120407060603027)) (node (lf 12953559197) (lf 98964502691892) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1117015860944044108) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 1130534361910591562) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 774702707851493400) (lf 882780300735184904) (lf 2483200005)) (node (lf 55528894341157) (lf 963853891597418520) (lf 130854635290686) (lf 55528894341157)) (node (lf 118211393151171) (lf 123157516910646) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080995317645164718) (lf 1117018060370149476) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 100059450884103) (lf 6124994653782087483412) (lf 385055)) (node (lf 1351106279510458404) (lf 126454307012636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079569) (lf 1035947767908483130) (lf 16175079569) (lf 16175079569)) (node (lf 2105595) (lf 1130534358286712852) (lf 2105595) (lf 2105595))) (node (node (lf 810733705035423890) (lf 622603) (lf 7453376400973216923670) (lf 810733705035423890)) (node (lf 1466419) (lf 11543347244) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 117661166649416) (lf 794701) (lf 794701)) (node (lf 3424537) (lf 16845717546) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397525) (lf 126453166358630) (lf 7010555471708161441828) (lf 88521223397525)) (node (lf 105565935550638) (lf 1008905279020564532) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820014244) (lf 123159932829786) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293511) (lf 6124985639985762959368) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 83571944439832) (lf 82472767504396) (lf 319495)) (node (lf 125906229502117) (lf 774704902915325980) (lf 7453367415764194721854) (lf 125906229502117)) (node (lf 110514274869385) (lf 1008906379203444790) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 1130494775062216712) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1116992772475125814) (lf 720657311219318804) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 1026906485403975708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1080990361923141690) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1130493676758532122) (lf 17249018081) (lf 17249018081))) (node (node (lf 7896026202252887867526) (lf 15301640199) (lf 7453232287984164061210) (lf 7896026202252887867526)) (node (lf 169328347856916) (lf 963864886713696300) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658228184424664121374) (lf 1026930673317609544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 138000521297968) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 94568200896536) (lf 7453277330577507614758) (lf 2214846487)) (node (lf 1153027620231053472) (lf 1026919679543509044) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1108012517094375590) (lf 136354743648356) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 675614717875765256) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 91268592222216) (lf 286739)) (node (lf 106113677893785) (lf 83571339903000) (lf 792726999885283370) (lf 106113677893785)) (node (lf 55530505183301) (lf 100064014319670) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 1008926170412744794) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 106507) (lf 981879282806915079) (lf 7453223273088327909388) (lf 106507)) (node (lf 11879637129) (lf 85767007715356) (lf 11879637129) (lf 11879637129)) (node (lf 119860392116362) (lf 1116998268757737530) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007269) (lf 1130496974353940492) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 900825487650652224) (lf 1071938082557460500) (lf 5570224147)) (node (lf 16040452263) (lf 8412535047308448284716) (lf 16040452263) (lf 16040452263)) (node (lf 16711868569) (lf 126456722931776) (lf 16711868569) (lf 16711868569)) (node (lf 3547567) (lf 1130525562998865952) (lf 3547567) (lf 3547567))) (node (node (lf 10805780617) (lf 1035947770123173978) (lf 8781650062872800903194) (lf 10805780617)) (node (lf 1107989974220161190) (lf 100067638165556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843361) (lf 16107044940) (lf 1843361) (lf 1843361)) (node (lf 3473717) (lf 1130534361105285182) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3219847) (lf 108860778528776) (lf 1335443)) (node (lf 11208532131) (lf 125354526933016) (lf 111062486171696) (lf 11208532131)) (node (lf 56630687899719) (lf 900819988146356278) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324303) (lf 1080987063388291168) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017453136398098442) (lf 12080734260) (lf 130851279847436) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 8855337961075482624028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 14630469690) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 1130494775867523092) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029701) (lf 105562445430848) (lf 8191120063133374562326) (lf 29138736029701)) (node (lf 16174686383) (lf 8043645201829859950636) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905947) (lf 1035933474525855808) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 16845684774) (lf 3293455) (lf 3293455))) (node (node (lf 119857170497674) (lf 1080989264223535204) (lf 7453340377673756033056) (lf 119857170497674)) (node (lf 864795044384964764) (lf 8486367063997741006900) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 1117018059967332428) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 138004682096744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 83572212465688) (lf 8191264170624869285896) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 1008889887871205400) (lf 13154189380) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 131953610063926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723713640) (lf 9150666050922397696102) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1187979) (lf 900819990092513334) (lf 6125012668180596998164) (lf 1187979)) (node (lf 95119232770189) (lf 10470015004) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429406352) (lf 119855223881786) (lf 131956429406352) (lf 131956429406352)) (node (lf 2105581) (lf 1130494776001740822) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 125353654517836) (lf 999881587628425238) (lf 1237015)) (node (lf 3959873587) (lf 117659287601196) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 126457259802696) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1130512369530224682) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 9329164394) (lf 11006705700) (lf 103914386186389)) (node (lf 12819284142) (lf 123157382692916) (lf 12819284142) (lf 12819284142)) (node (lf 57731273252903) (lf 131956025983066) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 8191020976244990836744) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 819740903416971292) (lf 6125012663782550487052) (lf 1368199)) (node (lf 1368103) (lf 9150359765465805717532) (lf 891817186803892286) (lf 1368103)) (node (lf 1646789) (lf 9150611981338590085174) (lf 1646789) (lf 1646789)) (node (lf 2056437) (lf 16845438984) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 475147) (lf 93468420816916) (lf 3288604689)) (node (lf 4228259887) (lf 1080949679992946716) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672278) (lf 131949851967546) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 16845586458) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 15435874315) (lf 8781415875692177211418) (lf 18143619768341)) (node (lf 1098981675319574692) (lf 8412724198492798189612) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195727) (lf 1035937872572366920) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 16443277380) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 774702705905336344) (lf 111061815083046) (lf 4228112411)) (node (lf 5033730115) (lf 1116991671688314932) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 136354877866086) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 6272586614173472079880) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 7453232278088559411208) (lf 1106053)) (node (lf 106113677861009) (lf 900803493458673688) (lf 111062083518506) (lf 106113677861009)) (node (lf 125907571875973) (lf 7896071254737473241142) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 1035947768177016922) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 94565113888779) (lf 93467883945996) (lf 1155211)) (node (lf 96768164659336) (lf 85769020981276) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167996941) (lf 1008916274136809530) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 1130507969470382092) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 12886040640) (lf 87970996813846) (lf 14161191059)) (node (lf 35737416622125) (lf 819749698637578284) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711753881) (lf 12885934144) (lf 16711753881) (lf 16711753881)) (node (lf 3227913) (lf 1130500274499485732) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 119856096428122) (lf 91270202834976) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 9150404814656219037748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 1035945568885194828) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 1130514570432561222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3408255) (lf 130851011411976) (lf 1089541)) (node (lf 11476983971) (lf 136349643374616) (lf 8191210149419573297200) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 12214435894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332299202606) (lf 8855473108646722584676) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 702640716170477700) (lf 1026919677798285323) (lf 7453367388276404027404) (lf 702640716170477700)) (node (lf 95669055742090) (lf 1035913683047907356) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 868410) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 16845537300) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 1026930675263766600) (lf 107762206408726) (lf 99516071190675)) (node (lf 16174686381) (lf 864785694911365164) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 105561572851776) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 1130512369261789222) (lf 3227925) (lf 3227925))) (node (node (lf 2214830107) (lf 126453166194790) (lf 8191264183819008819232) (lf 2214830107)) (node (lf 35738356211759) (lf 900818886621462580) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603338648727339044) (lf 131948912394316) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 5903588682303826657288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 8781650052977196253192) (lf 11074117765)) (node (lf 125905692565667) (lf 9150611964845915668504) (lf 13288407110) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 8486466144289054965814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194349) (lf 136347898544234) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433739) (lf 963870384875814966) (lf 7305604288900155785236) (lf 1433739)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1080987063388209210) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 16845553686) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 136348770959436) (lf 7010483408616565243930) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 126455380754476) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701911) (lf 13422805064) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 138000118644778) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 136348502573176) (lf 7453376408669798318116) (lf 103914654638221)) (node (lf 175926223028256) (lf 131953475846196) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 126458870415456) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 6124994647185017716744) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852274697) (lf 10469212171) (lf 7305604284502109274124) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 810733699934355484) (lf 8781650082664010203198) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1080963973644107830) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130512367248523272) (lf 2056439) (lf 2056439))) (node (node (lf 1187981) (lf 119855827861562) (lf 108861583835156) (lf 1187981)) (node (lf 7449468971) (lf 7379508371979579588652) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 7896107289032050409536) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 1130514567479771162) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 16644104312) (lf 122056126218266) (lf 1261025489527685140)) (node (lf 1098981675319459988) (lf 8855464070661142249516) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123160269373654) (lf 1080973869248757832) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260715) (lf 16845979722) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 810731499703140376) (lf 7453340380972290916390) (lf 6375858207)) (node (lf 13356277955) (lf 864791188308705334) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 1032298) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178857) (lf 7305604282303086018568) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 7010528434717234380808) (lf 1597573)) (node (lf 1008894837687255184) (lf 900803495471939608) (lf 7305766430581369323562) (lf 1008894837687255184)) (node (lf 1026930679425286276) (lf 8486367065097252634678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574827) (lf 119855224012890) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 96766418878476) (lf 1155085)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1117002666804314170) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 1130514566540247052) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1026926277485690944) (lf 90170020102166) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 963864884029112364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136353804779672) (lf 8412697187890150195264) (lf 136353804779672) (lf 136353804779672)) (node (lf 3178765) (lf 1103489671851704356) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 119856096591962) (lf 7453250305681208459296) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 963869282075623476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024067) (lf 1117012562409111628) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 1103512763877933126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 855758702970912776) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8412679151501408124952) (lf 108864402407486) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1116992771199696950) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436235982) (lf 1117018059967381604) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 139275) (lf 1116991672695062580) (lf 909804097522712588) (lf 139275)) (node (lf 26941055131685) (lf 117658213859356) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079631) (lf 1035945568885194810) (lf 16175079631) (lf 16175079631)) (node (lf 25233924200) (lf 1130514567077117972) (lf 25233924200) (lf 25233924200))) (node (node (lf 99516071190661) (lf 1117002668079775816) (lf 10067181590) (lf 99516071190661)) (node (lf 16174817457) (lf 8486403088396713525292) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956382669815962) (lf 981894675969966152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 1103512761730449446) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 93469494558756) (lf 18143888187405)) (node (lf 69823216705591) (lf 8855337974269622157364) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 126458199326806) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162439) (lf 630578721601978376) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 83572212711448) (lf 7305577262904345001996) (lf 13221798021)) (node (lf 15369347237) (lf 1116976278525526040) (lf 130855440597066) (lf 15369347237)) (node (lf 57729259986953) (lf 981884781439172662) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248952497) (lf 1130484879457419272) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695919) (lf 1035927979182309430) (lf 87970862596116) (lf 1695919)) (node (lf 8707709976289488486564) (lf 9150593952646429409308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 1080989262411497530) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 1130514567211335702) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 14362435670) (lf 90170288537626) (lf 118209782161559)) (node (lf 12282388627) (lf 11543756844) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451359) (lf 8855419050058031251528) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 1130507971886301232) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228684) (lf 7084252369413516525592) (lf 7305676356389798494246) (lf 846764701413228684)) (node (lf 869299194305052832) (lf 963869284760207412) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805189808295) (lf 15033417824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 7231799291609604079624) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143286557491204) (lf 85771235967004) (lf 87970325725196) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 8855247889082935050268) (lf 999907975907491910) (lf 15503515811)) (node (lf 58829979607107) (lf 900825483422728250) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 137997836943368) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 126453166161978) (lf 130851816718356) (lf 11879587985)) (node (lf 11879702699) (lf 8486313016404165951532) (lf 11879702699) (lf 11879702699)) (node (lf 118211661586583) (lf 900825487046672448) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 1130496975696117792) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 1032203) (lf 8191210137324945391642) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 8855473077860397006892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1080973870188331080) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 16443621486) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732825) (lf 819738698957897752) (lf 8191264187117543702566) (lf 35736342732825)) (node (lf 13624729795) (lf 963870381587251254) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 8486484176279750525014) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359083) (lf 87970057289736) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 90169080578056) (lf 548869)) (node (lf 87046201075363972919787536) (lf 864774695634288664) (lf 96768432144426) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 100062672142390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 1035945570495938646) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13490135177) (lf 11543085067) (lf 90169349013516) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 819740901202378780) (lf 1071978764487688286) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1026926274868150330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 1130491476795719692) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 136348770959418) (lf 909808495569223700) (lf 1812111379)) (node (lf 12819226795) (lf 7379517379178834346028) (lf 12819226795) (lf 12819226795)) (node (lf 15101255833) (lf 119859653066816) (lf 15101255833) (lf 15101255833)) (node (lf 3449251) (lf 1103489671583268896) (lf 3449251) (lf 3449251))) (node (node (lf 88520954912905) (lf 1117010364661170262) (lf 8191264180520473935898) (lf 88520954912905)) (node (lf 105015642742935) (lf 819754092120686644) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 15301640268) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 1130525565012131902) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7010555456314998652936) (lf 1204363)) (node (lf 2617548835) (lf 1035911484024651800) (lf 8781541985277836836906) (lf 2617548835)) (node (lf 56629748359235) (lf 109963377180726) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574767) (lf 1026943868799320160) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 80999653353768227677749252) (lf 12080021511) (lf 111060070252556) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 8043681221830785957916) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 126450682921018) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 1130485979774369812) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029715) (lf 1080969471201902599) (lf 93468555034646) (lf 29138736029715)) (node (lf 106114751783085) (lf 1080958476085575724) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586635) (lf 8855464081656258527296) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 1130496976098770982) (lf 3211535) (lf 3211535))) (node (node (lf 85772310036618) (lf 123154631475296) (lf 111061412429856) (lf 85772310036618)) (node (lf 12685058221) (lf 7379562419573154644020) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 123153758814284) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 138003608305758) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 810731504870522904) (lf 7453376393276635529224) (lf 4630683653)) (node (lf 55528357404677) (lf 8265123213309972791320) (lf 108864805060676) (lf 55528357404677)) (node (lf 127007486173379) (lf 125356540198966) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407076245678) (lf 1080990361923174502) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 100064618299446) (lf 82473304375316) (lf 647199)) (node (lf 1351106279510409228) (lf 10469851164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131956429406408) (lf 119853881704506) (lf 131956429406408) (lf 131956429406408)) (node (lf 2056429) (lf 1130488178931875862) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 1138764) (lf 8191246163922941165590) (lf 810731505810817156)) (node (lf 3691421747) (lf 981879282807177260) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 119860189937736) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 1130507971483648042) (lf 3490073) (lf 3490073))) (node (node (lf 88521223397517) (lf 131948912394247) (lf 792723701350400036) (lf 88521223397517)) (node (lf 12886466742) (lf 98964502839348) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 125358956118106) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 81372987424776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 83572212875288) (lf 7305586270103599759372) (lf 581639)) (node (lf 125905692565637) (lf 94568469331996) (lf 882809987549134910) (lf 125905692565637)) (node (lf 1646791) (lf 8855446061760190873654) (lf 1646791) (lf 1646791)) (node (lf 679987) (lf 1130496974085505032) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 100064618856502) (lf 7305649324896429572116) (lf 3288473613)) (node (lf 1433647) (lf 1035913683316555804) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 126452293746746) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 1130494776270176282) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386017198214) (lf 15301640203) (lf 93468823470106) (lf 963870386017198214)) (node (lf 169328347742228) (lf 8265123224305089069100) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658228184424395685918) (lf 8855464086054305038408) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 1130534360165761072) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 7895981166252251250712) (lf 104464745218086) (lf 4228128799)) (node (lf 1153027620096835744) (lf 1035926877456089140) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1108016365720617126) (lf 15301853284) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 8781325793804024987656) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 7010510420318724866056) (lf 548883)) (node (lf 123705863938201) (lf 105563317338136) (lf 104465013653546) (lf 123705863938201)) (node (lf 11953832472922519257092) (lf 7379562420672666271798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 9150593986731289870426) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 981879286095626284) (lf 738667311682322444) (lf 221195)) (node (lf 11879620745) (lf 10469457948) (lf 11879620745) (lf 11879620745)) (node (lf 981897982089117834) (lf 105561572507706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 1130500272888872972) (lf 2007221) (lf 2007221))) (node (node (lf 10134659219) (lf 900825487919087680) (lf 5903651740395191353366) (lf 10134659219)) (node (lf 16040583343) (lf 8486322023603420708908) (lf 16040583343) (lf 16040583343)) (node (lf 16711950537) (lf 12885770304) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 1130534359092019232) (lf 3383707) (lf 3383707))) (node (node (lf 720660063086346376) (lf 1035947770391609434) (lf 90170691190816) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 7896026217641687826484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821409) (lf 16643981388) (lf 17248821409) (lf 17248821409)) (node (lf 3522869) (lf 1103490773510832196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3416479) (lf 111059801817096) (lf 1597587)) (node (lf 11476967587) (lf 126454038577176) (lf 11812012080) (lf 11476967587)) (node (lf 56630151012419) (lf 8855337975369133785142) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438324271) (lf 123153758896224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293082253) (lf 963869285632622644) (lf 7231979437793722482700) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 10469605404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 15033172026) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 1130496974890811412) (lf 16577781943) (lf 16577781943))) (node (node (lf 83417800140907063963435012) (lf 13422362631) (lf 96767089967126) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 8412580083304722071596) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 8855473088855513284672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1130507971215212582) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 1117018060974129252) (lf 7453376406470775062560) (lf 1286173)) (node (lf 1564735) (lf 864790091615698996) (lf 1564735) (lf 1564735)) (node (lf 57731139264549) (lf 125352782102604) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408193) (lf 5460866824533992112136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 909801898499457032) (lf 11074084997)) (node (lf 11611185315) (lf 8486529178191163850776) (lf 130855037943876) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 136351656640566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662138928) (lf 1117019159881777254) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187975) (lf 12214919222) (lf 6272586620770541846548) (lf 1187975)) (node (lf 97318390243469) (lf 8043744272225569259548) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697294480) (lf 1026943867054456890) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2105533) (lf 1130496975025029142) (lf 2105533) (lf 2105533))) (node (node (lf 30238247673875) (lf 9329000524) (lf 6125039693076896153626) (lf 30238247673875)) (node (lf 3691405347) (lf 119858310889516) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 13422641224) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 1130514568553513002) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 1117024658043895920) (lf 7305766427282834440228) (lf 103914386186381)) (node (lf 1581121) (lf 125356405981236) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 136354072559706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 666607518621007880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 85771235573788) (lf 6272586616372495335436) (lf 1630343)) (node (lf 56628003266595) (lf 810733698726395932) (lf 8781541996272953114686) (lf 56628003266595)) (node (lf 13490495625) (lf 1026920779055136822) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 1130507969201946632) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 1138746) (lf 7453250299084138692628) (lf 9731940489)) (node (lf 7449485359) (lf 1116978477548781596) (lf 7449485359) (lf 7449485359)) (node (lf 12618104419007622332438) (lf 136347898544186) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1157561459784024256) (lf 1130507970409906202) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 13745439023113) (lf 868363) (lf 7453277323980437848090) (lf 13745439023113)) (node (lf 1098981675319574676) (lf 8855446056262632734764) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123710025162959) (lf 8855473093253559795784) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 16443293766) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 8855211858086892765208) (lf 122056931524646) (lf 6375596059)) (node (lf 5570601027) (lf 98964503085108) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498697) (lf 15436071014) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 84671522357256) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 8191102041038283653128) (lf 1138821)) (node (lf 123708011454617) (lf 109961363914776) (lf 122057199960106) (lf 123708011454617)) (node (lf 125357748953282) (lf 8043645207327418089526) (lf 125357748953282) (lf 125357748953282)) (node (lf 131957302001836) (lf 8855473103149164445786) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1269899) (lf 94567328989228) (lf 7010528436916257636364) (lf 1269899)) (node (lf 11141415048) (lf 864776895462899740) (lf 11141415048) (lf 11141415048)) (node (lf 1695823) (lf 1026930672914726970) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1103489670241091596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 963875882702389312) (lf 7305631311597431685142) (lf 10403111059)) (node (lf 35737416605713) (lf 864785690750566444) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354475983048) (lf 8412679173491640680512) (lf 136354475983048) (lf 136354475983048)) (node (lf 3260681) (lf 16443015204) (lf 3260681) (lf 3260681))) (node (node (lf 32437673615379) (lf 1080983766665396314) (lf 7305658338692754096160) (lf 32437673615379)) (node (lf 34638576050203) (lf 864790088797077556) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1117010363385823308) (lf 7181475939) (lf 7181475939)) (node (lf 3506487) (lf 1130525565549002822) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3441023) (lf 7231979435594699227144) (lf 872488965)) (node (lf 12013854883) (lf 10201579544) (lf 891809490222497840) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 981884780365316150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361574202983892762670) (lf 9150621013826612281444) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 774698310208405636) (lf 1035926879670681652) (lf 7453376395475658784780) (lf 774698310208405636)) (node (lf 94569476931722) (lf 85769021128732) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 16107044922) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 1130507970007253012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99516339626131) (lf 1035937874518523976) (lf 108861718052886) (lf 99516339626131)) (node (lf 132504104607917) (lf 900814488574951468) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 1080969472141819968) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277077) (lf 1130514568285077542) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 1080990361923141639) (lf 909815092638990368) (lf 15944730714125)) (node (lf 35738356211743) (lf 109963242962996) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 1117024657037197388) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 7010393326728413020168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 963853888912556043) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 125906229436579) (lf 1026904286380720152) (lf 130855172161606) (lf 125906229436579)) (node (lf 1646665) (lf 963870382929657910) (lf 1646665) (lf 1646665)) (node (lf 17248952559) (lf 1117024657439916144) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695883) (lf 981884783653765174) (lf 7453178241490100633620) (lf 1695883)) (node (lf 103915460010125) (lf 981870489130188828) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 123153758814266) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936815292) (lf 1130507970141470742) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 7305631313796454940698) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 11543593004) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 8412679177889687191624) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 1130534359763107882) (lf 3244321) (lf 3244321))) (node (node (lf 103914386137229) (lf 136348771008632) (lf 891802893152731172) (lf 103914386137229)) (node (lf 175926222913568) (lf 136351522422836) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 15033253984) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 6272568599774962565128) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 10470121500) (lf 7453178237092054122508) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 98966515908636) (lf 1071961172301643838) (lf 10847144912193109417990)) (node (lf 58829174317131) (lf 100064014712886) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 1130514566271811592) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 119856096297018) (lf 111060607123476) (lf 10805715081)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 14967038103) (lf 8043681241621995257920) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 1130525562596212762) (lf 3219847) (lf 3219847))) (node (node (lf 1261025489527685128) (lf 16643981323) (lf 130852219371546) (lf 1261025489527685128)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 1117002666804592712) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309867) (lf 16846143582) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 98966247473176) (lf 8191210143922015158310) (lf 1318945)) (node (lf 13624713411) (lf 900819985864540214) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 136355548954736) (lf 66528037642341) (lf 66528037642341)) (node (lf 3228009) (lf 7453178234893030866952) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 7305676339897124077576) (lf 1138823)) (node (lf 1008911880453062808) (lf 900803496814116888) (lf 7453340383171314171946) (lf 1008911880453062808)) (node (lf 125357547602052) (lf 864791191127326774) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856929871) (lf 1080983765792981082) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 24740152582149) (lf 94567329153068) (lf 7010555458514021908492) (lf 24740152582149)) (node (lf 32438747504683) (lf 9150449837458353291292) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 109959619084346) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 1130525561656688652) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1035933476472012864) (lf 7453223278585886048278) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 981879282807029804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136354475868312) (lf 981890278997311552) (lf 136354475868312) (lf 136354475868312)) (node (lf 3195149) (lf 1130514568150859812) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 1026943869671735392) (lf 7453277327278972731424) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 1026919677798334516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 119855223881804) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 1130534361642156102) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 136348770959367) (lf 8781505937789120135176) (lf 1409392645)) (node (lf 1351717) (lf 8486466127796380549144) (lf 111063425695806) (lf 1351717)) (node (lf 118211393167559) (lf 100064014467126) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957436235950) (lf 125352782151780) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 253969) (lf 1116991672963498036) (lf 8781559983183671934988) (lf 253969)) (node (lf 26941055131661) (lf 119857237147676) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079625) (lf 117656200593466) (lf 16175079625) (lf 16175079625)) (node (lf 17249018103) (lf 1130525562193559572) (lf 17249018103) (lf 17249018103))) (node (node (lf 99516339626117) (lf 109960223506504) (lf 130851950936086) (lf 99516339626117)) (node (lf 16174686353) (lf 8855337969871575646252) (lf 16174686353) (lf 16174686353)) (node (lf 794715) (lf 1008916274136842312) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 1130534359494672422) (lf 3277079) (lf 3277079))) (node (node (lf 2214830101) (lf 1117019160754192486) (lf 7010528450110397169700) (lf 2214830101)) (node (lf 96111964126363120197550110) (lf 9150485879449511854132) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260004) (lf 14362165334) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 5534689829625983565832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 1080947482513244184) (lf 7453151215494289850380) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 83571340296216) (lf 14899019870) (lf 12148056197)) (node (lf 57729259970569) (lf 8855419040162426601526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011731837104) (lf 1130485978969063432) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837190414745734) (lf 100064887128118) (lf 7010483405318030360596) (lf 927837190414745734)) (node (lf 8707655931444491223180) (lf 1008892086894460956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 1117018059967332410) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 1130525562327777302) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 14630871130) (lf 7453223280784909303834) (lf 118209782145171)) (node (lf 819754100241744018) (lf 8412679162496524402732) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364418639) (lf 981894678385999944) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 1130512369932877872) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 85772107743256) (lf 7453250308979743342630) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 8412697181293080428596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846534) (lf 126459138850916) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277830) (lf 1116978478555529244) (lf 7010483400919983849484) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 810733703289798684) (lf 8781650087062056714310) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 105558217064506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1130534357481406472) (lf 2056403) (lf 2056403))) (node (node (lf 1319057) (lf 9060565050) (lf 7453340371076686266388) (lf 1319057)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 12885524544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 1130500274231050272) (lf 3293443) (lf 3293443))) (node (node (lf 10268893333) (lf 1138814) (lf 8781505947684724785178) (lf 10268893333)) (node (lf 11437512784544503578646) (lf 1035922480751755308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 1117002667207360584) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 16846274670) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 7084369463003828371480) (lf 909818391173873702) (lf 35736342700049)) (node (lf 14161600707) (lf 981884780365168694) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860044900) (lf 981902373625217110) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391851) (lf 7305631303900850290696) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286727) (lf 3309935) (lf 7305649318299359805448) (lf 286727)) (node (lf 87046201075363972785569808) (lf 10201022488) (lf 7010555475006696325162) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 1080963973643714614) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1117010363385987158) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7379382255801213173892) (lf 11543863340) (lf 7010501415318493364236) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 864776894657544220) (lf 11879637157) (lf 11879637157)) (node (lf 113263322349706) (lf 1035933474257109050) (lf 113263322349706) (lf 113263322349706)) (node (lf 9224480056518695862450) (lf 1130493675819008012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 9060728890) (lf 8781559987581718446100) (lf 5570207763)) (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 16711868617) (lf 123158187999296) (lf 16711868617) (lf 16711868617)) (node (lf 3482023) (lf 1130512368859136032) (lf 3482023) (lf 3482023))) (node (node (lf 10805780629) (lf 1008926172627337306) (lf 909811794104107034) (lf 10805780629)) (node (lf 135802505322647) (lf 7084369478396991160372) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321377) (lf 15435874380) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 138001460822078) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3539321) (lf 104462731952136) (lf 1335435)) (node (lf 2885984291) (lf 117657945423896) (lf 104465416306736) (lf 2885984291)) (node (lf 47834058006599) (lf 8412616117599299239990) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 8855473106447699329120) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 12080701492) (lf 122055186694156) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 8265042150715703230492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 7114162234) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 1130488178797658132) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465171) (lf 1080969473014235200) (lf 7010528442413815775254) (lf 29139004465171)) (node (lf 132503030849709) (lf 94566456180780) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586587) (lf 9150611986836148224064) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 1130500274633703462) (lf 3244303) (lf 3244303))) (node (node (lf 119857237680266) (lf 1035953267681312868) (lf 10738270240) (lf 119857237680266)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1035953265466703948) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 1130534363252768862) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 819738704125280280) (lf 891787499989942280) (lf 4630814725)) (node (lf 55528894275589) (lf 8486484142194890063896) (lf 111063828348996) (lf 55528894275589)) (node (lf 127008023044291) (lf 126456051843126) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 1117019159479009382) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 100064886734902) (lf 7305586274501646270484) (lf 647215)) (node (lf 97318390292645) (lf 131951865233436) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159128375440) (lf 1080983764853276730) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056381) (lf 1130491477466808342) (lf 2056381) (lf 2056381))) (node (node (lf 810733704834072708) (lf 117657073008716) (lf 8191264178321450680342) (lf 810733704834072708)) (node (lf 3959857203) (lf 1008900880974053420) (lf 3959857203) (lf 3959857203)) (node (lf 630813) (lf 123158724870216) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 1103489672254357546) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 131950724382826) (lf 104464611000356) (lf 103914654638235)) (node (lf 12886466734) (lf 117659824472116) (lf 12886466734) (lf 12886466734)) (node (lf 61029942616135) (lf 126458467762266) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 7305577260705321746440) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 810733698323546119) (lf 7453160222693544607756) (lf 1122439)) (node (lf 125906229436549) (lf 8043555121041219354652) (lf 7453376422963449479230) (lf 125906229436549)) (node (lf 13490512009) (lf 8486529194683838267446) (lf 13490512009) (lf 13490512009)) (node (lf 1666396739890462770) (lf 1130500272620437512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 100064887291958) (lf 91269397528596) (lf 2214731785)) (node (lf 3288719403) (lf 8855473069064303984668) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 131948912394298) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952545) (lf 1130496975293464602) (lf 17248952545) (lf 17248952545))) (node (node (lf 963870385950048390) (lf 15301959780) (lf 7010528444612839030810) (lf 963870385950048390)) (node (lf 99517816152213) (lf 8486484153190006341676) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658223678075989245982) (lf 9150611991234194735176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 16443228222) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 8412490000317058220056) (lf 107763280150566) (lf 6375612447)) (node (lf 1597507) (lf 1035926878798266420) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 15435907174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 5903651732698609958920) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 7231871349203642138632) (lf 548899)) (node (lf 106113677893777) (lf 864774698452910104) (lf 107763548586026) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 864791189114060854) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 1008926171754922074) (lf 16175177957) (lf 16175177957))) (node (node (lf 352267) (lf 1008900883859898412) (lf 91268860657676) (lf 352267)) (node (lf 96768164659336) (lf 981870486714007580) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167996997) (lf 109956263641146) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 16442818572) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 12886007872) (lf 6272586621870053474326) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 819749697295401004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101141145) (lf 131954281152576) (lf 15101141145) (lf 15101141145)) (node (lf 3178761) (lf 1130494776941264932) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 119853881704455) (lf 7305649331493499338784) (lf 1269787)) (node (lf 1107986125593821334) (lf 8412535051706494795828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821409) (lf 1032268) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 134703328591940) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3359103) (lf 122054918258696) (lf 1597603)) (node (lf 12013838499) (lf 10201415704) (lf 130853695766576) (lf 12013838499)) (node (lf 56630687948871) (lf 9150485880549023481910) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438291535) (lf 1080987064327864416) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 981883684142137396) (lf 7305766414088694906892) (lf 95118293049477)) (node (lf 783720904639398026) (lf 963856087936237596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 15301640250) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 1130500273425743892) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 13422878792) (lf 7453277321781414592534) (lf 10182728842672787832836)) (node (lf 12953460909) (lf 864785693569187884) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1035933475868033088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 1103489671985922086) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 8191246169420499304480) (lf 18143888236565)) (node (lf 35738356244535) (lf 9150449850652492824628) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1080990361923141708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 5534653800828964536328) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 10200743947) (lf 8781559980984648679432) (lf 13221568645)) (node (lf 12148056227) (lf 1026904285038542872) (lf 111063962566726) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 12214845494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713584) (lf 1117024657037197418) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 12214255627) (lf 84672327663636) (lf 1433745)) (node (lf 130304007577765) (lf 8486484144393913319452) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429357200) (lf 1035951066443415610) (lf 131956429357200) (lf 131956429357200)) (node (lf 2007277) (lf 1130500273559961622) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 131950724382796) (lf 6272613645666841002010) (lf 30238650343447)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 53332690034767) (lf 131954818023496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 1130525563669954602) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 1117024658312331376) (lf 7453340379872779288612) (lf 88521223348365)) (node (lf 35738356162593) (lf 126455917625396) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 14630764634) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277139) (lf 8781316786604770230280) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122313) (lf 10469212167) (lf 84671790792716) (lf 1122313)) (node (lf 56628540203047) (lf 7084360458003596869660) (lf 909831585313407038) (lf 56628540203047)) (node (lf 13490495625) (lf 1035927976967716918) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 1103489669972656136) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 117656804573242) (lf 104463537258516) (lf 10805715085)) (node (lf 3154468903) (lf 85770363551772) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 900825483691229248) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 1130511268944838682) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 16107044871) (lf 104463939911706) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 8486529189186280128556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245099727) (lf 9150620998433449492552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195179) (lf 16845946950) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 9150359763266782461976) (lf 11140923430) (lf 4228112407)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 16107044970) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424615) (lf 7010456377123196321800) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 8781397851398063046664) (lf 1204357)) (node (lf 123708011454609) (lf 8043681219631762702360) (lf 11409358890) (lf 123708011454609)) (node (lf 109964384813188) (lf 8265006136212335362102) (lf 109964384813188) (lf 109964384813188)) (node (lf 1957999) (lf 1035947769519194202) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 1080958477897957420) (lf 7453250294686092181516) (lf 1400971)) (node (lf 11812520072) (lf 105563585773596) (lf 11812520072) (lf 11812520072)) (node (lf 5302214727) (lf 1035937872303685690) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1103490769752735756) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 981890281211904064) (lf 7453205264187376533526) (lf 12013723795)) (node (lf 62126769446957) (lf 900814488306401324) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159665246360) (lf 963875880487796800) (lf 123159665246360) (lf 123159665246360)) (node (lf 3293449) (lf 16845668388) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 7453232291282698944544) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 900818886352912436) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806339) (lf 1035947767908483148) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 134703462809670) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 7305766411889671651336) (lf 1409359877)) (node (lf 12013887651) (lf 8043744270026546003992) (lf 8781650074967428808752) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1035927976699068470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058063) (lf 1035953267077333092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 774704907479523466) (lf 98965375500340) (lf 891789699013197836) (lf 774704907479523466)) (node (lf 95668988559498) (lf 1116978477548535836) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101190345) (lf 16643981370) (lf 15101190345) (lf 15101190345)) (node (lf 206716307161192) (lf 1103489670777962516) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86321931657349) (lf 1080973870792310856) (lf 111060741341206) (lf 86321931657349)) (node (lf 132503030833297) (lf 109962706092076) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 1116998269160849472) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 1130525563401519142) (lf 3162391) (lf 3162391))) (node (node (lf 1946378261) (lf 1080990363466727526) (lf 999887085186564128) (lf 1946378261)) (node (lf 69823350956087) (lf 8265042163909842763828) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727093284) (lf 119861129461846) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178821) (lf 7305541231908302716936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 81373255860236) (lf 11074183301)) (node (lf 12148121765) (lf 1035911484293300248) (lf 122059347443786) (lf 12148121765)) (node (lf 57729259987013) (lf 963870384271835190) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194289) (lf 1103458883646619656) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 1026920779659116598) (lf 6125039689778361270292) (lf 1433735)) (node (lf 130303739076749) (lf 8412724189696705167388) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 1035953265466703930) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 1130511268676403222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 7453205266386399789082) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 131952938975276) (lf 12148170899) (lf 12148170899)) (node (lf 52232909938767) (lf 8412697192288196706376) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 16443113520) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 6641530511643681980440) (lf 999889284209819684) (lf 720662262378037388)) (node (lf 106115691323553) (lf 12080627764) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 131956428636256) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 82472499068936) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760533807327459983364) (lf 963856091493089308) (lf 8781343810401557757964) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 8264952078723155656732) (lf 909835983359918150) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1080963974583681078) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130525561388253192) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 123154631229498) (lf 122055723565076) (lf 11879456905)) (node (lf 7449468967) (lf 7896017206044386557996) (lf 7449468967) (lf 7449468967)) (node (lf 14430036119) (lf 8265042170506912530496) (lf 14430036119) (lf 14430036119)) (node (lf 3227907) (lf 137999044902938) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527668744) (lf 16644137080) (lf 7305766421785276301338) (lf 1261025489527668744)) (node (lf 34638307581975) (lf 1026915281496997932) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 109959619362888) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 2007144) (lf 3375405) (lf 3375405))) (node (node (lf 18144022470681) (lf 9150395792063801491480) (lf 7453376409769309945894) (lf 18144022470681)) (node (lf 14161584323) (lf 100060658876470) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 16107159664) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309929) (lf 8191047997842755108872) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 7453250292487068925960) (lf 1204359)) (node (lf 1008911880453062800) (lf 10201169944) (lf 855777394668585002) (lf 1008911880453062800)) (node (lf 125357748953220) (lf 8855301946572114755638) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826572574823) (lf 1026943867457142880) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42333143965709) (lf 98965375107124) (lf 792710507210866700) (lf 42333143965709)) (node (lf 58827831877675) (lf 864776898818342940) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 622650) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 134699570495500) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 738672809240461334) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 1026915279751823404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 981890280339488832) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1130525563267301412) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 1035951068926492768) (lf 104464342564896) (lf 85232590957989897477251082)) (node (lf 12953559221) (lf 1035926877187293236) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 1026943867054456908) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 1130525565817438282) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 702645113813434392) (lf 7453367386077380771848) (lf 2483134469)) (node (lf 55528357404707) (lf 963853890255241240) (lf 122058542137406) (lf 55528357404707)) (node (lf 127007486189767) (lf 117659958689846) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080995317645164718) (lf 9150666049822886068324) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385041) (lf 98964502642695) (lf 999876090070286348) (lf 385041)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 1008926169741606970) (lf 15101141137) (lf 15101141137)) (node (lf 140754200477940) (lf 134700107366420) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6641530511650192507012) (lf 109960491941960) (lf 7453340372176197894166) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 9150485875051465343020) (lf 132504104607889) (lf 132504104607889)) (node (lf 745549) (lf 1080973869248512072) (lf 745549) (lf 745549)) (node (lf 3293463) (lf 1130500274902138922) (lf 3293463) (lf 3293463))) (node (node (lf 2214830093) (lf 126452897923174) (lf 765702103586127908) (lf 2214830093)) (node (lf 96114251522628260181950494) (lf 900818889976905780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099004218327990436) (lf 131955757547606) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 5682263782215928414216) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 5682272791614206427148) (lf 73735)) (node (lf 15369412773) (lf 9150666008041444212760) (lf 15972810856) (lf 15369412773)) (node (lf 13490512069) (lf 981884782781349942) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 1130488177992351752) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1080963975187660854) (lf 7305631310497920057364) (lf 1187857)) (node (lf 8707709976289488486540) (lf 8486529180390187106332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 125352782102586) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884026638398) (lf 1130534358420930582) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819738705199775878) (lf 15033491552) (lf 91269800181786) (lf 819738705199775878)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 8412724213885960978504) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260709) (lf 1130514568956166192) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413179532) (lf 8412417942723020161048) (lf 8781415882289246978086) (lf 846764701413179532)) (node (lf 1153027620231151776) (lf 8486511179185817124916) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1108016365720846502) (lf 15301689444) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342687) (lf 7453160220494521352200) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10268778629) (lf 1116978478823964700) (lf 7305631306099873546252) (lf 10268778629)) (node (lf 15503581351) (lf 7379517370382741323804) (lf 999910174930747466) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 12885426234) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 1130484879725854732) (lf 2056371) (lf 2056371))) (node (node (lf 1450129) (lf 9329000506) (lf 882786897804951572) (lf 1450129)) (node (lf 12819243183) (lf 810742499382820908) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 981890277923455040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 16442982432) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929289) (lf 1035945571099918422) (lf 7453367395972985421850) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 1080958476085968940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843423) (lf 14362001484) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 1130511271360757822) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 819738700165857304) (lf 8781559997477323096102) (lf 53330676293657)) (node (lf 15235342531) (lf 1008906378532044854) (lf 15235342531) (lf 15235342531)) (node (lf 13282160193960349040712) (lf 9150566962934502342742) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3441003) (lf 7453205256490795139080) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p39031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399424f80e901e64eec06d939f1e9a0fbc21987bb0f861bc437f870f0ed201e40018272a7774c6c773937500d20f2c06e8375094e09d47a793b98eca07b437c93b78e4e03229dac093060a0acc165828ea767032439187270de21be438787bf000b001403c53b190321efa9d5d31b078e0f2c1e6837506421dec37887230ec2032413a93aaa75f1da43ee87c2a75b018c0328f32a757065c77253a984460ada9d3c22904e54e961f78432a7470aa49d0c2b901694e7e04986c109114e7636386c30cfe19cc1c783e507894e6e16d80b4a7330fbc273843689fb1b0427e539780560ada9cad3551df94e4e108857489fb13f42bc4f638b923d8a9c8c6c10936127c9c7cf5f1b623d729c6c0fd270f162c110531b812a4c6a9a7c5830ae94c167be8309260a4d2c9c3934f078e0f2c1c282811eb21b0c36383e5079a02f4179808f00d61b0474882bd27160c6c3bd877d0de21bd43b6871d254603f49bc80dd267e070c25181ad014a000c01e82a90c0a3aea9a7cf7d270e4c149a59321061201ac9a783c707960e141408f591d220f3415e8007092a4e2c07e80dca717227444a862711214d3e184934e800f023c15e80e5000d4e266d88f94a70f4c149a593211e854e16080810925fe3b9a9c1cef11b623bca9c0c0750002054a9bfc0a506364df638e937b90561df29bbc0990946037269ac8190e7534c669a8d310c4e34b29b9c6c50d8619729b2c73b26572064393530586124c14995809326ca01ac7be86c70d860f1c1e580dd079a0f941c2935526e60ae49bb47838dfe1e0a9bbc6c126ee4a8c9bcd3791dea07c4762537983d207b476e5377a6ee3d62002c00508654dde9ba8495000e129407486c50d861b0414482811cbe39cc32e8e7b09464acc32485c71c29001e17686c106364c643bd800700c201943788ecd1db21db46d882a90c0a3b6a9bac08d011e3b9a9b9c05326e3024c05a532b8612024c9b2806b1efa1b1c36286c305b60f1c1e583cd070a4c141f280dd26aa4dc47a18ed31eb23bac17981e9011a12540498061263203a49958e6aa6e33d649b7d36f1e2d4c3e04981cf261d4dbe15d8f42a6db20a439b533b80c24cea989c07501924c4c387536b89ce055a9b4c6491ea54d9e402874ca60b1b1c36180ef26094d9611982b6a6c7117c20c535386ea0f349a9536185fe4d7e19783c6a6bb0ba403180c926321c9c1e686f9078a1d941ba8270a6b70dd41e25359812602ca9abc1e902a54d560e2933ea6a70c6c9658270a6a320a43b0534f8d8e1b0c982534d90561d229a5c6c70d8a0b7c1718097060a08b415b534990521eea9a3c82b0e494d1617f83d7078d1d463a88202a60f1b1c3619306a6870f1c06e83cd092a4d0610080c926261d4299fc6c1012a069a988d3110362024c75153098cfe19cc034806b071e4c2299ec6f10e1e01d299dc10901921c8c39287270de21bd437c87510e921cec101819d0a9a055299cc10d02bd4cde39e88050ecd4cd60a980750e6e20a438753338ea64cc64158730a577012495d532f89ce2d8a990c09726414cb6049932b809202d2994c73f045209c4993c6ff0ed14c9641987fd905a1ff2991c76901921bfc395531b8d824c6a990c30505654c7e04a931aa63b08a4138531b822a06aa98cc31b262f032498ac77b262720a43915311835a06bc0d88ec31d464c3e02880b0a61b1b0424e849926173e746d88fa2a613035c1e5480f819e0f2a383c707101d4c1e06780f7260b0f941e35291a5221ad2981c67b0ce60a042ef530184be36aa97fc6c125fb02540d552958d224a5297dc30d078d4be636286c307820cec32e879789521912385c70b0f2d4b6e96d8798a5ef4b84386c70d105d4bd60ad838ea5e71a4436e52d7a5ae1e62978c34725df1ae4976c36325d720743c3c82d0f0d4ba634692e88e0b207c38287af07a11c36386881b0d714ba61a9836ca5cf1a2437086bea5cb1a4435c52e38e1a1eaa970c69d0db94b7e1e9837d0f561e3e418878e8f131e241e987050f5d4b7641792db90621e1296cc34506c52d260a8837c8e8b2dac2a18b488e131c243a252d79062206a96ac7050f260df23e9c8310fa50cfe4108788865b0cfc19680dca5a700ac01685a8a5a31a8c0a884ea855f0c1415744cf86060ac2262c4c501a2133a967c69d076e0dea6dac017005a105a6d8c09909560fec2464dab8d1a0e7c1b54da79b4e36ac2f485f51b6136ae6da85eb1b5d369e6d58da90bde369a966c31f25971d84964c8290ef54b1e25884fd0ae14b16068821aa587019c07a8185010d4b063e092bf900a1cf2118c0d501b200c2117c22f04621a1a95ec06d0956112a95dc06701fa062c95cc471010d4ade07a817f04314ad607a817f04354a7607a806703164a72959c51f25464aaa958c10d02814abe2c392ad894e13322c7c58f0da916162c286d4a55739d42968e76a5531a3412f85c2a54f02641fa8484a54b1294036845f07e61132951c587094e15d2950c067094a119c226529f80ce03e494ec46d010d1216251848484ab099c12a8030a5370e8c36a5299860e0aca94bc6b70b661f9640e84bf905a1f9225bc4b7097e037294ac6b725271b6c948c81b251f20c4417528d8d2a1ae2945c6970d714a2635c866106c149ce18b8650a4d30d2c1d78396a3eb49cc93485cd23e94a1e11983030509) (ReplayFast.packedGroup 6 0x1b042e493ab1b623e829d5cf7d1f3317342e48f98938b0dd498e47bb8d823b9477985cd1b623bc2311d31b0aaa4c147be86231dca172477b46f181262712311cf7d0c4618142aa85290d8a1b0c36086f08df34a3c3f146f19c36187c32e8e188c474c6c9ba85551efa3d6417693050d823c9477380630b9a3d2c6d884fd0f763d347a7849b03da14b406487230e4a1c9c37886f50df21dec3a487c90eca188c9d5827106ea0f141e683210c3e186470d53ab85721b042e68f4b1b623d3424d800b001e08940ce848108fa3c440d686270146266c745938b81e64dce02980b08c47018c24d82ed01921c9437a87c90e461bc43bd935d063e003c30c84808aab4c6c7be8f5905da4c1436086231b6213f42aa88031e4a3d3c7738f4d09423d2604887bb00c613f47a781ed1e92032498c8727079a1be41e2876506ea09d23ddc06901be03ac07480e51df639943dd8e8a9e9313f47a7852d03da0244031931b05723d2406480df01d203947328e8b279a119c9e24f498572024403187250e4e1bd437c87490f921d9413a827306ea002c007880f0796067423e80d3035a028c05b8e8a9007025c18282b3056e093414845558c4613f498d8f7d1eb20bb49828555100618149a58ee51e923cda9a5c08f00c608a49d3932b85524b363b192b590561dba7a4cf7d260a3d64311855510061814360867b0ce614b44c7c5df1c25200e04784fd0d8236c498d80691de63cd47cf81ed045212849ae80df01d603a40728f091cea3a6c3ddc17f00921c0e23380868aab023c27e86c11b624c6c17682b905760af43818649062e0c642aa8ef31e6a3e7c0f68063274e12849914635a6561d922aac6c10c0a4ad42aa80630f76263a2aac49b0c0a4ad40478f490aaa1be43b293a71e71156e10883e48aab024c36087271006032431a81ed0aaa079c2ad8ee31c163b8468e805301e6084405852b59d3a3c7c78ec09300a6271607980b48e0713f498d82ed0e06126c302863110061be43b289c51e6e29a603193a6938b1b14361865d0d82271470c93a70f7714b47724703857a0aec15c808f09fa1b046d882ed1d363cd478e8f9f00c64e9c02984a10ec61d9437a86f90e921c9c4018631053e1c0a27ec4b109f91c0e04986c11b624c6c77982ed01e6129405884fd035a3e7c25081ed0192066c07581051e124c3c75d4623a6363df47ac82ed260a19ec33985e70f7629a4049870305720aec31180f325664b3430292b51e394b369d293ad0d82384c31888030df21d949d38ee50a523cd2311c2bb0572023c9d682ed0d8219249e48319053e3924709862301e64b3406481971ded4b3604993ad0e4e1be43b293a71e1e4ad602980b48e0729a43dd808f260a4eb498d8f7d1eb20bb43818ee504524e9c3b186f50ede0aa430292b31de52df630d8e168e071eec5348703260a4eb4339867b0bce4c6c7be8f5905da03cc9599373256a4b349e393c516f94b363248fa0a56b1b0430285291c252df679a8e75274e03a49664a698f76023c98293ad0ce619ec2f3931b1efa3d6417686c726964ad40ed93ab27160af40728b7d01b629a29c5c08f1d123a0c74293a701d607849914a698d824e2c5b38b2116f229a4302819309123bca9d5c6c1092a4e949b4c09909114ad63818f591efa1b0495a93690942127c9518f94a56b4c6c06f80e901ca39649e2858b25694da69a587bb011e4c149d686730cf6179c98d8f7d1eb20bb43609369019e03441e38b7d042e0af42ba8f48a6d34d2c3dd93050ce619ec2f38f591efa023c9d6931b05da1b049518f49057a4f4c5be4f49811e3a247418e9d27724e9a5bec2ed0d822d9c5908b7916fa186c9d547bba60a4eb4339867b0bce4c6c7be8f5905da1b049b493b51e4a3b9c7a58e65093e03a49de8e8b006a1eec22c8f49254e3d349e880fd25464f4c9dd8f4f0a5a26329e8ce8b1dce4dd436386c103b63bec0d893d115ca11dc56753d3a63601a436381810b16088410d83c1267207729e8c1e10362032405393cf8e4620a438d53bda79e4da498293b51cca3d2c04993bd08b23d24079805501694f3e9b49305276a39947a587030d8e1b149a582db04b64ef40298459083e3d229dac097060a0acc9da934aa6d31c0c03486c70d864da404b830505660adc1e3934b003203b4043817f07c94da638193050ce619ec2f3931b1efa3d6436286c31dce03e49e293690cba4f1a9e6c093009202c29e5ca6914f2090c56f4ae98c362ba29e4cce50c3633829e3c6c11c2a338c0c98ae6a78b01a436393c3010e05fc0bd81d8a7871b1c9cfc04900960772381d305275a3df47ac82ed08aa4e7c9a593210e063a2c7928f4b01ca127c3dd84711cc91eee01a800500f209cc387800f0de21eec2194703a6364e7c9a5932126ea115498286730cf6179c7be8f590d8211c438193c18132128c24453bf96fa186c5bd539f88aa4c14339867b0bce4c6c7ac8f7d08e24ed49ba93bd0e064ace251939e8e070bb436093a50e0603ac0748e611cbe39d495986051c254e9624d849f1f251c0e9d686c10e063ccc7788f93274e18143b28ce11c261be40cb93b68e071c0c9d38769000a1bfc73a87c327491c0e3608ee51e6a18141f78ce11c2610cc0cb87c501921c0c39640058ec21da437886ff0e1e1f0c00253bda60a4ed404993ad1efa3d641768f251e96)) (q (ReplayFast.packedGroup 6 0x50246988eeb263650441e3838f065e0cec1408b7f0c7a501c5bc4e51a8120f1a698cb2f28124d7c5c04b2fa5f219ac33f867b0ce61b14a0c8eed165e0ccc19792e31a620ec4728838b050e0a0477b85bd1c9217a471e4d31a5f250647768b2f065e4b8c19183330cfe19cc6988281071534c631e8d311df12cbea0c8eed25f219ac33f867b0ce61b145c083b107762cbc587833b16fe0e2c14382811dee16f45bc85e916e14b8e97183af077634ca971cc75076230723ccc3d125c61e62a0cd31b25f219fc339838d28320cbc5c0941f161d506633f8673071a4be4a0c8c1d1a66507e1dd8f68a83319fc339838d25f23da41d883af18e94be633f867319d22c8c197832319120f1c775931b071a4be247ec5df0bc612cc320412d8cfe19cc0968ce9283223f4a048eeb263650441e3838f06760a046738ce10c7a501a47ed419025a23f47754bed876e301247ecce90cfe19cc98d838d180a23f45f68c8891fb23f447f86c1198a33a436386c307be0ca419c81a701ba08446688551283b129c7ba5419825a1cbca0c8eeaa8374bac1b05419a63633a4363867f0ce61b0c1ee838d19124be66028bed876e3da25f4c3210c8e18ea397ceeb270a3d62096c6c70cd619fc339812d0f3220c43bb87850e5e5024775931b28224fdc1c7836d078e0a045f492f9000d2fa604a86c1034e50441409409078e4e149fb86c70cd619ec3629345050e0cec0ef85bd0c7a026c7be8bed17d250541218e310c3e38e25f6cbed1c7a090c16254178d36154c36e472f8e5e3da2a0ac34706c1504e7c1849b1f1538b604a8e2ca82350241e54e2d856a00ac97f412d8e5e04b2631c45d007601e2397ceeb075a1cbc1dd83af1a661b0470d80950d8e1b0c1ef81a7042214f4716472fa6360eb439783b12636025436386c10cfe19cc361838d18b630741ef81a7042214f4631540b86c21e343da88270d711cbe33f8673071a31d2096c6c70cd619fc1cc839b06a20d2c1a3829d025a2fb41b693f71dd504b6a08940b05723bb4736931b1daa504c74980ed279a50340e28eb51e0605ac98d8ed501da4f340e28f0303c6503475a806102a61cdc39e8829100a1cbc3b3812d263a010c79682891e31504e15f82bd1e320a347ad54118d82502c776809526363b54a098f0303564d540878e931d6a03840b69410a8274c6c76a80e702de5046a07805f00ea1c3c388882910561d84398931d1e5a04b474982bf057a3c641438f5a825b0254360940d1d6a04b40d681a6a81b0254360940ca81f02543608035006e3a4c75a940d821e07240d4540b9dd62fa6a04938517d20f1aa04c30d05fe001a5f4d31b27ee1b1c335867f0ce63d6419d832907960db41c7828117d218f45f294078c3e3df29c2d31b0cfe19cc1888007061a0f2c1e39385071d50161a583bb07314c3e077930e9cff05bc0b68ea926aa39fa417c831105e4bca9fdc34707321e64418881b0d6d4c1e77386051de54aae07a93069cbf4aac72f47038622001c18683cb27f60c44003830d26121b1c33f86730d860e3c1e383e5280a0a5c14880f502fe013438154058952500e33d86732803178c32253ff895203729fec2e705d23c929fdc311000e0c3497d83cb270b0a0497cd2f90c794dae0308f4f1e964e140f8936a8dff127424c86fea7f303b49e653f7821e4bfa9fad3f527ee39fc0d78e82a7ef06ec0d88ea6a7eb3aa477081b51d094fce78481e31db54fc607a8218a7b30d1c9ec53c7a78e3b140f08ec6a7df3bec0f081e31dce4c6c766462f80c61ca43b380c90c5e09da9f6c2a927d703249a3876ea7b720a43b64e87a7b63a1c74553e982de01d29f3c6c11e9a36c47a5535d812e0c1415982b70572088c9ae53e580c64c7413a85cd1e954f8e40c8764a7c33b347568e6527bf05b40a953dd81d2039472c53db85820af478853bb8eaa4eb640c8712a7571b0473a8db11ce54e7603193ba9daf181479a46ff9e6a36c479946f580c203249b281568aab1b0476b4007a60a3df47ac85550dea1bfc0038f349daf139427385791e6d001e3608db11e66127c765867f0ce60e3c9ce83c510060f3406d830527563c9400393ac8dff15547be8f5905da4c14360867f0ce6018c984838f273a0f14407880301a6036c18293db1b62123400d802d07ce0fd497f93dd1db23b5c766849f0b9a4e9c3b486ff0f8610cc22a84591cba062c04353dd8d8236c41e68f431ede3bac24f81e9000e4acc74853db8dea3dca9ecc36125b60e629ebc8310f314f5636093689a6334ac698861f1a654f4e1b093d1a5d61ada9e3c1e303d23b829c9c76f26f60c7a37ac5551da64c142aa939d1006036c339867f071e0f1437a81e903e21b0477593931ee91bd69828555273a200c18280d30ce619fc1c783c5079a203c9e38f7d093602447ac82ed0d823d0c0038e9126aa3bac08492a31eea14b437a80e9257639aa37ac22900c64d7406482b905761c9478b86f500a61d2405881ad03393a1e15d8e86a587012c9614c7398ea31cc30f8c6ea78f4c1479553bb806e01d29d5c6c103d207c47728f3727274e4c99f52eda5da1ada401c67f0ce60e3c1e54555a60a200c2aa46239e6a17347c945558aaa4c1431193ab27763cd29dec82b0e394c5e98b831ea7774c147be86c11b624ee679993b58b8e3ce29d6d2b31d114eae7be85550c46) (q (ReplayFast.packedGroup 6 0x510c75155218cf619cca90552f89e23e4aa96c30b28c554ae1d686c70d821b0c7ae92a31e0e0f841e78c88aa5319ec33983010c8a545c2f155278d821254a8255258d82548c2bc84f11f39534602f94d0aa0307ac0469500aa4712c425a8f9ca91f188ca47552186025002a8fc0990911547604c86c1091312b4244551b8d825412a8cc6c12a2a3cca3acc0970e4a20ac379872310521d64387808d00be0acc15b82b9003200ac111822d1e1e00e40088075049204140b4835f028a3aaaa8bc6c12a2b12c4a89c4f10af153f602f94fc85f30be404681eb00be032439388190f7e1b047a68f252a2a3d2c27e84b12a263b32a8ac05f0d820fbc2e6843709ca129c2bc54ffaa2253faa89c57902120ddc27286f4aa231b04a87c4a72a0951a639388190eca1c8c414870f1eaa025c1818f3d075a521402f946905f60894a3682b704e205a4010802b06ea0ddc0af8edeaa1b540ca678f4aaa07108424b9502aa170bac17a8f26aa130c1ca6a55078d8212d4a82c57f0ae9540ea678f4caa0304241bb86f4a9ff148c7ba54fd8b9a4c8aa7dc6c1278153e679b8fa70cf619cc7ca85e729ef1734670544385f6510aa7ac2ad0016066aa79c3750795536604c86c1094603fca6c848ca9e3172c7d554e38c36187c9e4819315c9529602f8f9d294a3e427d0c03501511cae07380e929c63c22319c72b0fba201c7d182f3261a0e5436b84a51f263e8ca7886470c66171c7d054f199d219ec3398ceb0c32177467254ef9f4619ec33985e70c463392a76d3ad0ee153ae25793d4a9d303a424b93b2a5970c84965931ca9cf03a40708e8ca9cb03a424e85cb2765538e9a28f5ea9c312a4320865729aa5384a7180dd00d601b4a0154e39ebe1b1c36294e2a9ab025c15b802129a9538e0498e9b05be0af444054e19ebe3d341d686c70d861b1407e80f31e120f84a6fce9b05be537615e9494a9ab1b1c362809705660adc06e822d29a9536e218807709ca05a40b054d980460372a6bd3691f05535607982e2a9a7025c18382b7005e1b04257848ca9a3171499154cf895219ec339809706060c1ca0054cd8c82518c32b8f5ca9973e9c2738edea9933d3c745852d25663d32a41c6571d1a3d8495994829f173b7c7c58109072a068223ac4751941531e76a8edb294252a2a62d43d1e85530e36b9460a6233c347c59311072a0ae40d0800b054d1cb639680c8a9833b742968edaa97f3e9c296930aa97b4f9c24d8f54a96f5174a5b530b8d824c2aa5dc6c11f023e146d8852d1f0552e69f3852d1e9d52de7a282f31f1552d6064872310521c3c03c54b382da0552a58c05f02de0552a53c05f294d52be0cd8541034152b609693071df152ae74d8ea30a5a52a63028480a8bb0bc4a2e54a781921c8c414870f00be529601d845900f1528e302949ca9430bc41ca800d001e068423d82aca767116c02f93b2a93f36c47cf549d8a523312a4dc16f284d52660b79434a74b4e947ce84971f45525e39180c8a92b0f3c1ca8b14a92751941758f44a923032498b872310521deca2d8f4505763c6298ad3150191523e1149322a7071b0424c849d2705523606483cf262b4c54190548b8d82126424e8f83291336c47c0548786660acaa42d48505ee0be479654859e7a0bd47c55389a7123e7a68fc3cf1a3d520e2968f5ea903177c228547f8d823d147a686d70a5a385aa3ec5cd274d51ee36086d7072a148c66554798c0a3312991d32304e55156360849b093e5152a29d453019120b63028f44902f20b440b8666a8b31b04a2c83af076e332aa3bc6c1182a347c1dd8c82a8eb0fcc20b546d80be51b2a39c395077951c69d6877e80fb017c03e546f80a202caa36c03900e951ae0b780e705d24cd2a34cf55058e3c8aa33c05f2625519617882e71eb54cf602f933ca8c7176432254618c0a3e7aa06c035006e3a24a068eaaa8bf017c01d845d00ed1bfe36086fea8bb0be47aa545b879e0c8299ac05f27021f743b482710016000c99a538180be1c5c39f9380a61b128498646358c6a09d2a2cc6c128af317c1d88bfca8ab3c246d88f06a8a71ca43d3c8050f4d4cf699e8722a8a33d6c1bb8ecea89f0bfc1e5544d821207a4047839506ee066ca1a8d350e954d1e00880c9268e1bcaa25c7dd0ee951260869446858f08b4163544780d213d40b0544585f63c923e2c7a90f89510e04982c9056551063ee874ea79f4f3c064543f8e4a0322a1ec097060550eea0f83d4858f025c16382b491fb19ec33988fca87305b47595437a75a1c7aa1ac10902a550ce17f83c6a863023c153542fa5fe043c0ef542d87620f42a15c2fb056d50a6419879b905a1e6aa13c05f01ce078c10081531a6a1d5273fc8050ee5069e36380950d82069c97f810f03be026c98d8e7f1d4a05c47635425814a508e3ba87dd0e414dce04980f1059a4dcaa10d3451dd1507e40f87ae860708cc18182b6a8332f44a08ca2f02522b12a03c7dd0df94d7e32b8640a6571a4435b481f9042207a971c72b01912fb6776931b1da920e676987e1a6363baa3ebc7d70fc220e2597c16b06c51cbe1a38362825b04b43978eeb1ed24c6c36386c317da2cbc33f867307192fb633f8673071a0f349718bed19d12cbe1ee8b2ea5931db4964831aa5f309f41c54d3184524cac98e4b2fa5c63222397c72f025b04b433f8673165e) (ReplayFast.packedGroup 6 0x9c432383af06414dae7b084e71d9d3c1e2108f4f1e9a3b341f7936b09ce1d043e284309c2b06b405948798d82387470c86271c29158e7ad8e011ec90cdea7f86c106220cdc03582fd0ac6125443c94cd1efa03fc06e899b0c56264a43cc49505fa1084a6c935f2749158e19b82fd0ac607acaa693452a8e159a2b1c33705fa50f4035831129fe063c36386c10ac64ea49a283c707960f341ba83851e0e53347be942701fe536406e80931326076c30288791e1206c474d54279df63b3407f816f02120374a13809303623a2a783c08d00be18cc6fe82f301921c9c40c873b094a3c1a9d4c563066e0bf4a1e806b062253fca0e94cd290251e49d49468a9033df407f94d9291203729d4c6c1275151a63608f551e8a1b5c07f899b01b9507625384a90c6637f47c88e011f293e462528f809c031b041ca86d7199537f625484a51f3918ce2528f4a8ac70cdc17e94ff0ac60f2c1ba83851c024d7c7be8dfd0c66546c7ba4e018ac60cdc17e83cb070a0dd4a7f84a91efa37f4a0e8633884219cc33e854b09fe18ca6fec563066e0bf41e58385287a53fc046805f1d9a53641798edb01922664ab587248c670234360810909ce37f4700862d0de9158e19b82fd287a53fc046805f0c664d7ca5b80c90e4a20ac3e48f912902023402f8337287a0bf4319935f296e032403594ff0d82158c9d4c39511ea4ea2319c337287a023402f8633095252dc064872510561f242548337287a129c9844633866e0bf4a1e94ff011a017c25494b701921c9441587c90c663e467a28f7d29b226647c14633811a017c064872510561f243a494ff0d82158c1ca8ccb294e06840cf86d71f220034953956f0c65158e39488050fb61c9441587c9066e0bf4a1e94ff011a51a436b94d90ac63d341f7854308f952264168f82a8f350f4a7f86c11f2a15e4a9293d528f20e5466286052a2e3e4aa3cc4f11e953e563608f951e9e3e9c6d8839528f23e7aa40c72510561f2419b943d2a224c26a7f808d1f4e3d3ca7d89991f3d3c1e76c94991e0d26661f794a88acf07ac0f68f84866f19fc339833705fe0f2c1c789990ace0bfc7be930d093653649d284fd1f3d266619b82ff261253fc3608999290203fca6c935f01ba3cd47be8097132618147925481866e53fc4cc935f1efa0bfc98486c129023dbc6d880ff1ee6037404b89930c0a3d0aa40c999066e0bfc98494ff0d8219ec33984212a423df42f385cd131a4ea607f80dc93330cdc9a293a9094e26629d4d3a9094a3dbaa22d3451e014ea62548f7d1e560cdc17f83cb06ea023402f82f70b9a18d631a80c8933307b40f08f0a88ff0bbc98e4337a9fe1b0419b80ff08fe12549af941316ce522223fc33701fe53fc046805f0d8211fc7c29551094e07849af8579290a2d9c27280c91f021c9c27e88191daa1ceca58447f866e03fca7f808d00be1b040f6899926be52147be80c90e4a20ac3a487c916ce3e040368db11f0620b406e82fb1e8a1814a54847f001a151c0ce482d8d82025c416899296cf3df479686c10cf619cc21085cd0bce262c4c68e131986385c06e861b05f638547a28327053e2d9a4ccc3371e5a023402f84a3094a12a47c18f81290a3df41f785cd01921c9c40c87bf0866116c7c34337a9fe1b0419b8495133215e4a9484f126171b0424a93692749266624a86c10ace4c347d3849f0936527cab14567892a4d7a19bd51129fe1b049d4935f066e3cdc79e86d701fe332c4cc899b01ba0e54a22433783d6023402f93a926be52140648729100a1f6ca7f86c1066e10846d8930b0ace0e5466294c31995159e036856726233d3c6aec0ff2ad1159e03681eb26be53fc33d86730dae159c2728d5d08aa52026aed4ff0d8211946ae530b83d6023402f80c90e4a20ac3e4876f0e9253fc3609469261603fc1ca8229294211f447a819f054e028c0d682b9016e3a8a19bd48529fe1b0433d86730bce558c98885cd1316384c6618e17072a1b5c30d8f4f066e3852988c72510561dbc3a481eb29fe0234a3480ff072a08a40cf81a1054e4c4408282b91d8606e49878ea2a6bf0c049af53a9895252149d484a5290d4ea6a7f86c10cf619cc21085e727523cdc79e93b58dae4ed470b53a983d6023402f80c90e4e20643b280db01aa53fc36095710b9a330c70b839507761b5c7a793a904ed55c60f5808d00be0324392882b0f921dbc3a494ff1f4e51a42518633072a52840cf956f8a8e11f2ab6c7bd2ad720ac3e45569812e0bec06e556781f60372ab2c4f702c1558e360867b0ce63e547ce85e70dae385c6658e1b133218641ca8e1d1e960cde17d8336aac3017c064872310521c3c03c800326450cde04b82b3066e03722b3c6d70acd521e06d80d529fe1b0433d86731f2a3e742f386d71996386c70b83950c323d2ca438e1caabf3c94a218e88aabb53c479e555b9d26510c7a25559805a122aaabc67f0ce60e2c0b254b1821252c2aaacf7d061a0f1c36086c70d864a8c1f2555381924d940aa55518d82553aa01c4212805500633d867305ca5002aa7d2a31e0555360c781e1278e3c0caa5c3850795552617f94d8aa8f1b0495155458d82550e04c848caa834c2406e553f8c8e33a430f953da792338aa9dc627194954e61bb8605180954de03582fd01b954d636092a31df954ce36092a31df6510c74255319eaa)))) (q (q (ReplayFast.packedGroup 6 0x53fc36386c10cfe19cc3618c63261a3874744849f093652f404b83031d324a8c98583e128aa36c427e83931f060f3ca3b4e998d824e22744c6c12a0a3e9a70ed3911ec9318e17c83371332318c9f384992a0e3d3a631c49d2a0654747a74999892a54223acd5091e7d0be619b82f9000e0be418683cb0952191414082f9061a0cdca58875905ce266425486410c8e0f1c1e68617011a017caaa8f3703da4c524ccd4b10eb20b9c17c8321861a0f2c1ba83c7079a017c98e876110521dec19086470f9312a4320475985f20c341e58375066e017c25494eb296e3d4c3ac9463070a546c7a5845b1e0d1d66a58833705f20c3425494b70c8a1714a758f4d07960dd430b808d031e017c33d86731e4a55542f193fd0c6a3d249bc42f9a9620cdca7f808d00be1b04a0082f9287a524c064872510561d243b787c90eb2318c4cc8e1d1efa3e046d88f83105a1814a54800d001e067415481ad05720af474980f3016d3876a0e9493280202343608395198a23d40d0819f0016041408481ad054e0ae415e82bb27aa3a24a638e010c0a3e5427e8f929333318c3ac9401011a017ca58833705f250f4a4980c90e4a20ac3e494ff0d8238747be899927823e0a70ecc630eb25004046805f29620cdc17c943d2926032439388190f7e1c9441587c90ede1d24a7f86c1072a331466588f50342067c006800b020a06b415382b9057a0aec70e8e891c02189c984843709ca15e2744cec31d463c8c02b8e889c3b1b04a7f839511ea332c04680d1094e128c98494ab0dae02c476180571e45318ea6282f88eb35004046805f29620cdc17c943d29260324392882b0ede1d24185875918c612a4322952d0b8a3e049d98f8698c70c2c03594ff011a1b041ca88f50342002c15382bd095253ac32280dd29c217140798ea12a5a53a474c4759861650f425486452a5a17147a593b31ea50be6a0094b129fe023402f86c118c6521406487230e4a1c9c414882b10321c3c3bd87490f921d943ac82f91c3a3e047968f7d1b623e0c9d394a90b8a0fac9528f7e9c3b53fc14d941d290a1b041ca8cc527aa387476b8f3c9c3b500404694ff072a068400081010d8223cc665805f263a4e9c03a837527ca05a40af8f8a85f31d64a00808d00be318ca4280c90e5220143ed872310521c3c19b94ff05f23e047c88f4500da53540678d1f254a3dfc01d807908aa114426384e509e215ec2b08f849a3f19ec33985de85f31d64631833729fe1b0c36282f91e7a5464a538f3685f31d64a00808d00be318ca4280c90e4620a43bd94b1066e53fc36086c30d8a0be404b8f0f276a035c06d85c51a3e4f9470d86190cba38729f2c6c10c4e187ca4f8cc49a3f52c4046805f01921c8c414870f1f3a522403c84552932114217cc75918c652c419b94ff0d8e1b04361830f1eaa4f9c7a5941d08e601b417c8f950dae266c06e80fd07c2347c77d53b5812e032439188290ef618d499183750446516415a93a985720c6a787c0971e1e52c23acd401011a017c631948501921c9c40c87650e4a20ac3b787490e4620a438794b108421d649d483951e5a51f47be53a98ce619ec2f394ff011a1b046628ccb11ea06840cf8cc3001604140d68627054e3b0ca5282b9057a01647518e8981e602c23acc67318c619ec21085e7290a5004a5894ff011a017c36087591e5a3d147be80970b9a384c9918e170446186c5bec2b505724c5a3acd4ff18c619cc33d84210bce5004046805f290a03243608b7d1e7a3c943ac951b276a3cda3acc0db09461d641f78f3496fb53fc63186730cf610842f39401011a017ca4280c90e4e20643b2872310521deca588e892752025c5be8647262e0c8415c9459056a0dd4111827096fb19cc33d84210bce53fc36093e50b9a2df443c53e5811a52c4a8d8fa729ca3eaa9d4c4210d823d549f285cd19860eec70b4e8998c619cc33d84210bce5004046805f290a0324392882b0f9252c406a80db094e128c7448f0f856e51e41594e899eaa4c242e6947e98c7500419b808d00be3c3c9d4946501921c8c414870f1d123e04796822929a24a947bf8c631f0d3a26046805f01921c94415876f0e9212a4a5894ff0d820e5466588f50342067c00581ad054e0ae415e82bb1d122fa602f80c90e4e20643b2872310521dec98e94d1076e2fa29d4c4a9066e4ea4a848f44a753500425494b1066e53fc046805f0cfe19cc17580c90e4620a43bd950927521154a61864706420e2ca2c54c38952530aa00c1eb03c255442b34f0fa8020cdca3294b129fe023402f86c101921c9441587490ede53ec796839511ea06840cf800b035a0a9c15c82bd05763a26744938b1e1d53ee39388190eca1c8c414877b0952017c98e93a706ea17142e5863b0c8e0c84a2c8f86a8031084a5884a9299e50047a281eb2752116c7a954c38c82033c264547984460ae4a3c54b7860a5352a58c3371eb1529e36b865d0d82386c33d86732943387430c85df1c2d4e3e360938ea93f0ec4190549989ca13dca808edea913023402f80c90e4a20ac3a494ff006600040018035033a51e475181ad057202e2a3cc08d00be032439388190eca53fc98c827106ea51625becb7d1c25509e36b85cd1c2d4ea6046805f01921c9c40c87650e4a20ac3a4872310521dec38794ff1e4a3d14ab080790b8a0004001863b0342) (q (ReplayFast.packedGroup 6 0xc9c18182fb1e890c9e33586c10c660c9ca1e82fd11e64da463143278c66031c36089c1064e02646d8848d1de200b40d54327938219aca428633018e04b4360867f0ce6357404a931b035623cc1c98101021e0bec19385791d063d74302952e9ebb4c6c7a68ecd03de37f2741c05f1dbe3d5479e81ef06ee4ca4791432785f61b0404a81ab021e040498d80c7025a017c17c8d591bfa4f9c74c8f351db63aec11486d706ee05b46058153053e1cf45898805064e1d9c63b861904ed37f636080950356043c080931b018e04b402f8091093618147928ead1d9a05b41bb81530e7a201439480c901ce038477d93551d15356606382f90d8202540d5810f02024c6c02f8f551f4e3c8c047930d0e7a20143948d59019135760638ef118c601b46ae49c18c661b04a8286730cd619ec21085e7290a18cc063805f0d820be46fe84730132123401683e707ea4bfc7778ef91dea1eec22c849f0dae10cc4e087bf10321c9c06480e125663a0a6fec6730cd619ec21085e7290a18cc063812d0cfe19f49d28dfd263623cc1c984ff05f633240478e9b0c0a188c7cf8edb0dae3d7274dc6c1012a06ac080931b018e0be476f94cb1e7a0ddc37a8d5981ce03846ac4dfd8ce619ec21085e7018e3be47728ef518c603fc36b85cd012e0bec4df80dc91e71b1c36088f298c7031ca564633818e04b406d8e9b287a318c3198dfc98c7036c06c866b287a3d8c98d86c101aa06ac0158c630cf619cc21085dc9eff3b34a4d8efa9ec7031c0968ef929b24c1a74dc0c7094e036c06a812d0d823a6c6fe8f63035600ac15b86338c661814a6c84a51f253d8e2528ef09d37036ca6c8e9a9ebb139c7024e9b818e0be4335948501b6035409686c10cfe19cc7ae931b03560e4c0158101021e0adc78380e701c233246ac86051e124d5474d4cc98ce619ec21085e71e9e347c6644f5d892a036c06a80c7025a3be47728ef3260e0244a2182b71d06088c07094fc9e0f1254063812d00be3c1c04780c90e4e206439d8f230c0a3cd476d8e191d753c8e02f8edf1d86386479e4f07892a036c06a805f00de158c7928ecd01220ddc064936527c13a860f78edf1db638763028ecc9c330ddc9ef4d599e1a4d547514d1f9eaa17347924cc99eaa3c947668cc78dae0ddc6384cc189ce52ca631c67f0ce60e34142499985ea3c924c8c5cb1ded23ce04a933f0356007c08788f301b9263e01b898b82da01d2479c0f101f6077a409d3490e1d19ae254935e8607031c3608eed1e8a02541814563818e1b047798f4d06074e5c0d542f983de07cc76e931b1de9031e06380df05f20c0ca738093000e0cde18684a92a810c0e17c80c701ce511217cc0c701d2039ca7f82f906060cdca9a85631ec10cde18194ff05f21b0433d8673066e01ac17e94d90cd63df4a408f83094a3e443028f870bba171c709466ba9fe031c19b82fd29b20c0c06f86c1072a331447a9537094e19ac70094608cd753fc06382f901be0cdc36088f52a6e1294335867b0ce61b0c36282870b7a3eac2ee86bf1982330c2f58cc8866f0c0ca7f80c701c20be406f86c10cf619cc19b8e931efa024c9598f830c0a386c4c88759094a03741958e190c3e263a3accf2d1efa1b0433d86730bce3e042e68e12866f0c0c14d94ff018e0be407386c1072a33143ac84211b620cdc70086051f2a4a8c78443378d82031c06f94ff06060e5447a88f301ce0be4074829b066e03741958329198e320c32788130f6a1ecc1ea47598d8253fc181839505f2332c662867b0ce6179c661862708eb3cf4a788f9c866f1b046658cc50cf619cc252941d0bce330c313955c860753fc06380e905f2039c360833729ce54d47ad8f651e7e024c7b083030dae3c9c23a8f631c2d11d606380e9066e0be4a7380931e7e0c0c68f4337a9fe031c07082f901ce19ec33995312a66556c19b806b287a0bf47a794d928d21294a0e8f530bba171ca3f4337818e0384aaf80e72a660be4a9894ff01be1b0433d8673066e11d4ab1806d26221b5c70d899b01ba0caca5044758d8219ec33984210b9a179c4c58e170dae4c4219bd4ff05f21b0433d8673094a179ca4385cd1c2e0cdc36b845b1f490cde3608e131c2e356430d84b910f10be6254935f018e03a4a7f8f5b0d8e1b0c78384a926be031c07487591eb60e54a7f86c101be539c04988f301ba0c2c79140c7866e11d4003847505f2125419b8617061a0f1c1e586450c820f341ba8647133253ac14080c72aaa318c70e86ff1e6d387602f92ca98c73d7c24c8f609333185c4cc94eb1e9a1264aaa8f4e88eb0be419b94ff0d8e1b043618c6308ea4c3470e8ea1072a3314665862b1f4e4a8c1f08f0d079e320a750c2f908ea1b04a098db1261511d663182f9092a3a84a96830b29d611d47c084971f0511d6a7594ff0d820e54a70847519893a8617c84950d823a847ae948b1f0a544c7c04f5da9fe0cdc7a4c6c70d863c1c791c67f0ce60e2a787c1ad04313c1e1ee8ed69d433a8463182f9092a1b0424b94d705f2127424b833729fe0e54a93829b0d8e1b043628f9f25660b7c74e82bd16393a8617c8495066e3a8418594cd29d6125c7af4ea1866e3d6c17c94ff0d8e1b0433f86730d863a847ae938f09323d8495184fd07c20e4c76bd45928ed3a8617c8337092e12747af951d1ec1318e17c8495066e) (ReplayFast.packedGroup 6 0x263608db10132031c31a80091de118d636080990c6a0024063805f0d823ba476293751df203a424f80c90e4e20643df84a32a8a0f9c1fa8eef08b210c427284e70af23bd231ac0c700be4c6c77493751df203a424f80c90e461c9c41488190e1e1efc2519545005a0f9c1fa8eef00761164a6d40058d821554063800505f212b42bc84f51ec50016181950b0d8215546d8809908e6031c002938f1de23ccc074931b0356043c75c4005860615543608099000a0026aac81aa800b542c3198473018e017c77c8ee91dca1eec24f80e9094655141fa8eef08b25584002800904e518ce3608db1018e017c25794d32a8a00b41fa92ff1dde3ba47788ee51dce00ec22c80e900f21c3c414876113224e9a2aac0c7025a1bfc319943d18c64c6c75086ff0c6650f463186c1012a06ac08783031d4a4c6ca2e855500be18d47c98edb1d763d3401b816d011e4cf40648495261a544c7cf46358dfe18cca1e8c630d8202540d5810f06063a9498d945d00be024431a80c9092a4e9424c849b2a263e9a31ac0c7025a50f437a805f0e4620a438786350c0a263c75646358e4620a4387805f131e3b0a319c5550dfe0c0c06386c1290a18cc98d863503de0be4a8a8ed88c6b0c0c37f8555290a18cc36080950356043c752931b1f221bfca4283030aaa18cc04a931b1d4a1b040d5802b0202043c665867f0ce60e4c31a877b0932126c744477b9c5a024436080950356043c0808ea52636017c06487230e4e20a440c870f0e763c8c5be877b281a3b2c4c58eaa8ef7024402f80c90e4e20643b2872310521dec38d82b9018e04b418f93190c325164991827508ee000c112837701523b241658e8096fb017c7678eaf1c323c9a31ac6c1012a06ac0878101263637f47414633818e3be46318ee91de63bc47728091093618cc0f782f909fa3b12319c0e9012e031c096805f01921c8c393882910321c3c3bd87650c663b141bb863504e218641118b7c8c6703a404b80c70c6600ac08682b5056e3a9c15c80cf273a0c6c0b48171079a4e1c770463380da025c063805f0c6651b403a8ee3006600ec116803107e63bba319c06d02d255922aac6ff0606031c0968555287a318c98d8ea51d421b04a2e950f0c6526061e782008c67318c36080950356043c080931b08424e94063812d00be18cc04880c90e4e206439d86f513021814a6594b31d85260602f8ead19823d3a37ace1d1dbd18ce02f8f4d1db63aec7cf808f02da139caa945558dfe0c0c063948517d24c6c2aa82f9094e3d8a2aac3030dfe52145f486c1012a06ac087810100564c6c7528ccb2a0a1bfca42830317d2025498d8ea50d8206ac0158101021e332c21093a500be2604064872710321cec2aa86ff060652145f4931b13021b0404a81ab020219fc33983931d4a10849d286330dea38b415c8cc8930319f4339842109fe19ec2f380911f463b6c7cf862309ce2602664c4210ce619ec2f3805f1d364c6498b85cd27920ebc31a46f59ebe5144767936b01221bd2319cbe9012a4c6c75286c1035600ac080810f199610849d2805f0c6633246ac808f291d332e06d82b71e0d2fa621093a5018e1b0477c8ef31dca3d742e68091018e3ba407493b31ded1bfe06386c10952357437f806b061654b47788095267e06ac06e810f1f291bfe6ae84a906062fa498d8f63060612a46ae8be9012a4c6c99f8ea50d8206ac00f810f1f0e0c1c080950b00be1bfc2bc84e519963c947658eab1e6a023c0b681550e7a20143948ebd0191332e25486c10dfe15d41818d5d17d2025498d8ea50356007c087802d2a16332c31d8eb9097a1132665c4a90d821bfc2bc84e5060635745f4809526364cfc75281ab003e043c7c383070202542c02f85c519964e9c04782290ed253443ee873f1d7a3b6c1bb81569d7b19fc33983930606031c09686c70d821b0c23c8ed725460f8237fc303095235745f4809526364cfc75286c10356007c0878f87060e542c02f8ebd1e4a50347658eab1e6e023c0b686ff26253af618184a91aba2fa404a931b267e3a9436081ab003e043c7c38307005a542c6658eb925663af47c552b388ca113275ec229011e017c2e294d1274e12643b48edd1d7a1f741bb816d27013e1e7ca80dc9d733b647c38eb89f2b1b1c9594ccb9d5a3e1c7664be9aa16031c3608ef31de23b94a8980c72a123b9c114812d01223ba4074805f0d820be477a938329a22fa431d8647262e0a7c2908cca9abb12a436386c11aba025499f81ab003e043c7ca830b01ba4ace07e80f303bd3e562548d5d26363d8c1818ea50d8202540d5810f2a16500c18386331f233cd47c5cedb1d763e1e1bb816d26693d8e06386c103de079417c934f1d8d3a9607380e9272a539a319c3ef092e0244a8586c1012a06ac08781012636017c06487230e4a1c9c414882b10321c3c379873b0eca18cc75285559d963aac2aa94b29d4b1b0404a81ab021e040498d805f0452004401b8ea506ee4c72319c6c1012a06ac087931b1d5a3b343198f249abb12a418180c70d823ba477982eb0122357418586450b8a3bdca748f5d83ca0be49518ee09abb0c0c0638ee90d8254140638ee501220bac17c8ef529ca3bda4e0d46529263cfa319c16d27390c9e0638eea8607031c09686c10cd60c9c7768f7d012a06ac01683030c0a12162428f828607))) (q (ReplayFast.packedGroup 6 0xadc01081a7064303fc17cc4a701b9069e335809d012e0bec15b80c30ce619ec2f380050d82398c73e8e731cbe509c73b4197865e3b5a061c02b004219fc339838b0306057a05ad3cf0151027633d8673013a02d4a5681eb03d2159c7c18f2d1e8a3df476a84fd0c0a179c7c087590b9a065c67040b581863bb40f782f9016a3b12061c1eb03d2159c76a80b589fa0c0a04ed375016a19aca5681a7064e3da433f86730726030c3608395013a3cd476d8fa300c608a408483771816301436b86271f3e09dc25885790ed213943ee873f02ad02761ca84210cfe19cc1c980c30d820c8407b809d0a52331437a860506ee3cf2153c52d29820ddc79b409d872a1b0446188c717fa301423c852d0dea181423d81091e7a3e9ca9182290af21394a8081570e7a1cec40288190df61dcc3a58011054e066c019809d057206b40588ea2864f3da4339866b0cf6179c0d394ad0cfe02d41c98395064e3cd476d8fa30c460ddc6014327834e19aca56867f0ce602d41c98395064e19cc33d85e71e560ddc76c8edf0dea53da193c6730cf6179c6028c030c0a11d2190c0051cc63974a9c8e7c834f19aca56867f0ce602d41c980c3000a1b047328f451e9a3c947668f5500c604241bb81a708420c84258857909ca055c39e88050ece0a34788822504e10c863608f4f29721b5c62f41a78d8219ec3398f4b0bce347c2948c58818f11dc5fb40b59e8619aca568327066e02d406384f7034d031e7a1866b295a0cdc05a84fd08420c9c07b80690d820c847c18f0329763df4416860501ba119c9e280c715a206c4749432189fa1084a5683210ac651ec74c4563872a1b04a514321872a13f421080f700d21b0478694bf11ea037423393c5018e2a3c0d88ea2816b0c9c07b80b5034e0c840bf80f700d219fc339838b02be0094246c32901b902d6339867b0bce0c9c07b80690d8e12347c18f2d1f023df45b385cd0c0a26cc67080dd03262b949e180b503b51236339867b0bce03dc0348395091a3cd47c98fa30b9a54f447d855586560372246c3950ce619ec2f3848d0c0a33847cc93b8891b19cc33d85e70d823cf47ce8fab0b96330c670847719491216a9f8ce6866f3d0c33584a7094a0cdc7c18f9f1f460e5436b94ee866f0cdc7c28fa7072a1814a7c43378ce619ec2f3852d283a0cdc2b18758866f1b041ca8e012aba330a193c0050d8219ec3398e631cda39d473e83950c0a331472f84fd0bce53dc739432182fe088495b85012789069e0bf80692aad02d619180b4818f03dc9e283232799030e06182f105de3cb2061c9991e89002647e863c800b00140d3800906120f1c1e583cd06ea0e1406180c7268a4f1c19084ad11e5031e06180090aaa0012061c005064e4e14004800501864c141938095061201ac99f83c70d861b1c1e583e5041e037425a8385034e3b3c0f88f6081870c9c002800906120f2c1c28375078e0f34a1e934511e6031c19084b51ef9002600286c100120264061931b035600b424680db1005030e19b8009818600240028485000d18ce4028734818f069c063812d27de18149f94485800a4c6c186880286431b0404a81ab02024cfc0d6931b034e0c84a4d81f11e150c8676381e71db9030e00481a7017a030c00280c700be3b947748321012e4c8418282b705720f1c1e5822326a50c8606381a7017a030c0028c6306423b9a181c4b52a41069e0028303090a069c2aad4eb2609069e00283030aaa121418483cb070a0dd41e383cd287a02643609345064e4cfc0d581a711e606b408084af1efe0bcc7be4555800a1554aa48ea4890b0c0c04c86c10c6606ac016848d01b61212319c303066f002400280c71dca3ba41748633000d0c0e00280c7025a1b04181943d06120f1c1e583cd06ea0e1419b872b0aaa025499f81ab1d4a06b408093450cd63dfc2b1c6051ef90cde002830306120f2c1c283c7287a1b1c36185630dfe025499f8727260a0f9410783368e4f1b0437f80950356040499f81ad000a0f2c1ba83c7079a4d147bf82f30cd63df237fc0c718c63b9c173866b1dd1158e002830306120f1c035805f0d8e1b043618327012a4cfc0d593f70202069c1f2820f01ba125437f80c9011e02442b146ff800a0c241e5837500be1c9c40c873b0dfe50e40a946ff818e20e20d3c6c1012a06ac080933f035a00149fb830907960e141ba83c7079a50f4035805f268a23cc0d38f7f01a21254047934301923aa401b933c8607001433f86730606155498d8ea50c6b0e3ca27455581d2039c00280c728423b82181c0050cfe19cc18182e507960c9c98d838e860700141819409090b4c6c40180048607002400280c71dd23bcc77283030932126caaa8ef48607031c7798091000a017c064935d0e4e318c7738819061a1d944e283ca80130014063867f0ce60bfc1e587e1071d001606386c1000a3bb404a81ab005a1214063800517da3bb436080950356043c75a816d06063a94a07812d01220024796943d1e8a27043028f7d0aaa519c0f881e32a9e3e122aac495092e54b47c04009818e00145f6800903e2078c244d5511f09002618180051eb6031c5f68eed0d8202540d5810f1d6a05b4752939d0e1e20a439b872305d20244080805f0192055424a849909ca15e47c240058606031c360855501320014035943d138253ac004848905f1) (q (ReplayFast.packedGroup 6 0x1c84a1a815728e60efc052816902de15641e681ad232e47ec2c1821c88a701b4229463585ea018c046921308470e5411482ad0ee220643b2931c881347cc9189179243a40e489f90b100c60ba4046822901d207a40848035057a0aa49a587710ede1dd42e2881910561f7437b87130e4a1c840088079019202a4204842324c64a9493344fda2c645b483a916900c60bd404582bd1a61122623d82ac890b15d42bb84db0a7111ee73f874c88f345c491e819708f247aa1f1c2f500c607aca3983e3263911e617a806303d602349099137072a042498e81a128821da21f1c76510321e921edc1970a6e515c60a430387c61b341ed4197a3d604b61bb9136801302d433f867300124c6c31a4009816a0bfc1e580b505fe0f1c004832f2641002619b80b505fe19cc33f838f078e4d14363867b08f2076c0cb812d001213f418185e71efa0cec3608489090a064c57794e315d5002609682ff078e0bfc360867b0ce60cec14680090bbe3df423d852d0913386c43c861f1c2511ee79b8f4f1d3a3c7c7d282ef057e17249a5447981ee4cb49b080b4832f02d4339867f071e4d1436386c10cf6076c0cb84fd0606179c7be94ad0c0a3c9477d8e8b1e9606c42e68acf08ee2aca0cbc1970cd652b20d5c7a90f99065e05a82ff0ce60f1c360867b032e0cec00485df1efa21e430d86fe832f14b433581aa818720a43a340b59ee63da423d8197267e070c9aa8091031e19fc339931b071a04b436180c30d8e0f7433e8ed708f211dc244943d13823b4c03081ef0dea0a247438f171d663a4402180e501691bd60618f5888f73da40cb80c3066e02440c7867f0ce64c6c1c6812d0d861b1c1ee8ed708f21224a1e8289138211ec4e08f591e0207bc03080eb079e4dbc98c447b81224c6c7638ecf0dea0f3c23d4489832e063c33f867326360e3409686c301861b1c1ee84888e47022c07282c1007e0292139c81910561d743b2877d049609cc2f4831e8e3b0044a0387688deb4c6c7638ecf1d92079407583cf26320ae415d8e2d1d9919f6048933f038606b49aa931b000a1b047338e5d27ba396472d82eb00c207bc01e867d014a1c744158725019212649518e768cfb001415c82bd1c5a399223dd43d00ca248476c87370de9030e00280c3051639aa0d5c67d1e9d069e016841c8187065c98d867f0ce60e4c7b480950d8206ac015942b031e04b498d81a70cd6030a0d3d31b08f60ca419d800911fa3dcc0d38f7c88f711ec769448989123b5a2b3c0672571030e7b98ed70dea11dc06183771e4a181479e448988ee3b4c061847b86ee3caa061c0c3181d065e7758f69032e1ca4a1e86c70d821b1423d8489066e0a2416d8f7325460e543608f591eea14b458e82bb1e2d1226a62872888f71ca41458337800a39aa0cbcf690d861b1c39f83e10e5250f400283371cea3c242b38049287a1b1c362819705120b6a19bc6c30d8e1cfc1f087290d8a11ec19b80f90912119c252865d09911226394873f0d861b1c1f0847b066e1c8c1ca875901f250f44e086c5274a12240498289273512261ca81eb287a4dd433d8673051217743b084890d8e1b1416f8f651e1a3a1ca4a472383d61b0c36383e1287a27049ba86c51e7e3d5477d849b01d60f3c144865d1ea61924492949089131c8c302953e866f1ca439f86c30d8e0f8423d81eb287a27049ba86c506161cdc25486410c8a191c19b8489072a1d6414082891dae0b6c3b0877b032e1c8e39187bb1dfa039474247bb81d6038c746477b892e11e4a95476180ca3dba391c0c90e4620a438d87611dfa3c4c74681b1007e0afc05247619d0e4c5a3acc6c1009601249e193f5151e2a4c23b8a8a89133cfc77d950d1e9603ac032948c866f0c2c25486410c8a1b0c36383e1287a0cdc04d82811dae14b4a6494831e160e54244447ba87a00143608e651cce11ec730473f8e5200143ac8729000a1cfc3358729051650f400286c11cfa3994302839529391d661458e6c8e7f0a2c73a473da7d60ab239bc4b32a591ca63948eea8e6b025c94c472b809e4a7a394cf691ee602742948f488187030c1d88c3c8e4f12c42f346ff8c32385a33ec6051f4d188e0318272864f019c19345679e9a3d7c36386c529bd158e2c5821a88f70e541e78c8908f6320a244c3cf191211ee23b8c7c88eb1ca406443378d8e1b1416f81db066e0e5423a847b0a5a3c2ca6e8e9c88f71b046418b1d079e0af474244758d823bf47468f61036214b454743378d823cfc7458efb1e9e06c41e7852d15310c9e2828501010d088e024819781da4dc2063c0632899030e3608c05018e2ff204eceeb013a025c17d82b700420a9c04e829b032e556c1638f19007e3cb4031866b28263df47c1808d290a025c17d82b704463e041f785cd01863b5408481e900221bcc41587250f7a03249cc80e30911030e0028e6d013a025c17d80c3056d065e04e809705f60adc01082a7032d069e0d38c730c4e186463b42a781fe129406e4197813a025c17d82b700420c840cb41a78d8231646378477186d065e33f8673034e0e4c335867b0bce065c79a8edb1f46188c6638f9e832f027404b82fb056619ac33981a70cfe0e4c19382a7032d0c9e339867b0bce1b041938f3d1e663cdc79c852d0b8e3162193c67d0ce613fc360852918b231447cc94cb1f39069e04e809705f6) (ReplayFast.packedGroup 6 0x1ea43ef47d98fba201a3e8c7dd0fed1c0640287008f9f20143ed4757900a1d5a379c82b0de51ee641587b88eb720ac3ad4667902a199a2a4c7d90a9113663e884d88e031f3c26c40118e02004237ec6fd00211bee37d80108def1bdc00846f38de60042377c6ef00211efe1ca81eb05e20ef223fc06308fd1dee084806126ad1dd60f087e0899f025c26742af812e0aba3b7c0fd255d02e604980b88b7b1a2c2de436f8d1a0dba1b8c68d06e1121e04c848689170264245428580d60a1215bc097056d0ac604b82b08567025c15942b5812e0ad229ac6c10a6914de36085368a731b0429c45338d8214ca226c06d08990596034816482cf01a40b3408780ce021a058c093016102de04980b682c701a40b1416180d205822ddc68b0b75170e34585c28b7f1a2c2df45c18d1617021b6c68d06d90dce346837286d71a341b546bf8d121afa0d2c095034906a604a81a88a771b0429d444f80da113a228c06d08a1112e036844a801311cc0044765800a4eaa3a3c3fb25791cc6027929c8e5301ac9434725800a39d2389c0051ce519ae0028e66885b001473243b5800a39b2155c0051cf507be0e7847883cb0c349ff40b3816648f20afd2c90551048e075810502e206bc01b939d01931c444158731025d02ce0f780b303ca48ac17580c90246458c83a916922ae022c15e82290e51048e091921305d601a411487470e9a057a091c08d05d64774809919721220e5407481b1006a0af433540c9a426200c1758069011e032486a91631fea41d401b8063045203a415e82a90ee21dbc3ba881910561f7438987650efa1c843dd931d063602940b48123076a057c016877a8193023c40182eb00d207ac1ca82ab04520ab43b888190192057c0b487be81930bac047839504520ab43b7882b0e4a1dc440c87650e261bdc03181eb005a0404244882d01d203249d384950b8a20e40da8037002201e42168455089a42d241cc5c5092a417401a801100f210b422a844d220120b67e481b51f710aae047909121d20af408281b5055611ec0cd480380d205e499c41e583ca48aa3f0c08d020a06bc0cd41e583ca484a3d2c10d0edb01a40af41e5816607bc3d281e523d645c43a3c069100605f487a41e580d21f843a38ff522ae079499c90d4840301449ac41e5879e07940748229011e0bac0498171273a1c3c389882910321db43aa82a904020ae415d81ad271645723a3c06910064ce43a3480385d6023c1148395055a1dbc41587250ee220643b287130dee07ac0318105091206bc7ff80e9006e03249d3801100f212542e283e7084a115422691ac8e8f0bac0478229072a0ab43b7882b0efa1c943b888190eca07ac03180691f92438407483cf01924e9ca2d84950b8a191c31091070c86033c3a3815e8fc30bac034901322c6465c07481eb072a0f3c3f0933921d11f860b881af0dea08023d2c08f05d602cc0f791eb04521e940b481790f7e20643b882ad0f9b0e548b847bf8e2640b487a87bb81d24e723d2c22905d601a40af8165002e00b4080810d0ec243543d281f309ea46123d2cff5006e03a411480ef011e0bac049806927461dee1148063011e1dc43b7881910561bdc38987650e4a004403c93a70192109422a85c5092a11348c0476987420b6a3b0c0ef0126385424447478202005c1ca808f05d6024c15684890ede06b441580b10efa4ea2059c0b324551cee034817f02bd02ce0f791eb0166484a139c0630ee209cc3b740b385d6023c11480b30e761d1c83a9157057a1ca6154876f10561df4394474784520bac85291a501ca0af40d887468eb30af4852474d8202043424487498e9206c40d7905c8e9342040da90e08e8f023c1ca82ad0eea1f74390848900020292394c2eb0e511cee8b88229011e0bac1ca82ad0e761224080810500d243d40bd815e8e7703b40d693cd05721cea39fd1a5035e43d239dc76f10561df417591a50e5303ac1e7831a816708a404782eb00d203d40bf815f02020434059872920ea435407282bd007a1cde154876f0eea20ac3ee877d0e420c6c05283cd1e1d1ca611482eb091242940da90f48dff0af415d908a816701a40bf815f002e0404012822905d602cc0d691710913023c0f583950912066a059c0f501651bd604787570ea6201441587730e9253d233ed37b0edd19aea1282aa83df07bc91e866b22da478c904912f011a07ac1ca810905ea08a41bb82ad0ee21dbc3ba881910561f7439d87a30e9e155ca39819b02d20f340fd81ad27e24672335d1eb242645c4114808f05d60e54156877110321d9403182eb032e4c7231ac04926b1155e0f5806306ee50d227ec04901da4d620f7c1ef247911e604980ef0165108e29e82028813024c9d041ef881207bc8f191dd2026458c891808f072a07ac08494af01d2017c1ca808f05d61d2c3a68819100a1c4c3b982ad0556000c15c842327d2465a211c05f261e262c87443bf8ab2155ca2983be83df10240cb82f500c6108c7fa916d22d24444074808f045207bca35931d266a455c3b2816d103243543b8930f05720aa2211c2f500c6023421181eb05ea024c9049129203e51ac074919b266a03bc0b690ed039e51ba204c409032e102427e840908f202340f5863523c64774809912321220bac1ca805f01d2042401a82bd05561dc43b78775103220ac3ee873b0f46))))) (q (q (q (ReplayFast.packedGroup 6 0xab43b892b51a6a50fc2ab849f20ce42d40bd865b88ce021a1edc1ad0cb50efe0f581e123550c9669a8556813b010418082ef0452023c0318325043e161c04e9039209e412c1ca81eb09421cf204ec0410602087c2c3809d05de023c03192b70712196c85890bd2172419c1ca819707b612841df87fa8cb70c8c9fc4325864a42949fc902c8cb3196c32c86d491e7038401a80748f7f0f343df83751006065a0cdc00b0e1e01d400080030911002e1ca82f101864f6c0cd800b055920ae0788053059a4dc20cdc39503d6066a410c3a90c220b82190c2ff0641188611382a91042092a236c141029204441b542e987d210c2020c04124550b5603481e484e70dd423f41238406029c064d3bd0ea50106020921281671ccc38f4041a2e2048c0b491eb04520ba405982bd019206c44e088f3008240b43959246824745c48f5822905d202cc15e82a928961dcc3ab80e5011e018c06481e10362270410192e311e601042bd8495248e40b407c846d098d02ce8b890a5019247ac05982d5024640b20afc47f04e6493a091c1e1024603cc02880eb26e208a404782e900c60ae4154815f15a21fd43b892b5079a4f8ca1f847f0c420dd44154409a776080a091c12321e90b5620480ed23d6062416a440981da102247ec2bf11f923ce01a80e111e52bbe053854304052bae1a383969527505496d8396938303ac0d882bd11e5266602c947493231294225498f86c21e1c3d683d09243055495f86fa9187129426348318e6e1c3a3ddc7c70ea10b5602482d5010d1c8609a824f0061102602480c901d607d48f5822901662704204822905ce0aa43b893e326b609c216ac46708121bfa0dcc12f0c661bea064d1eb04520b9c0dc80e901920b5484082bd006a0aa4a2587210f750b5607e82d48fef1cdc38787588f771fdc2a380a48eb301d401a90a48e6f08a49a8858f84e20dd41e142d5819206e407491eb04520b9c16a8169214a0af401a892085ab08a485280e905ce023c15e80350e6d09ce9938a92819346940dc80e923d608a404780b301de03240b48273261e073c15c8219079a057a139c16901de03a40028229075a43d40828f7104e6472402982d50b1e014c077808f079a10240af4479845e09a216ec3f30899032616e805303de11e487a81ad01910b768e480e905ce0aec49240c9820a1eec01b80c8837347ac16e8831234a263c0b48229011e06e47dc82bd02be0f349c641b982d203d40dc804d010e119c3ac86ff8b361fd20dcc2e70dfe42940dc91c89063469495d902c8b3749642e5924e8b1f0884418858e84e708a403182e7011e0aec46180430fea0aa413987710eba4f8c37b824b049209c42cd83450d420f4c3d684bf102e0c761f685b085bb0b7418e898f81ca429218ec2dd063a40b242dc1cf26b10c7602480df0812019c059809301be47ac11482e70fea0aa43b892b527c61df4138837513220c741e692590b9220ae415925a85bb47ac0598999234a08a403182e7011e216c7dc82bd0fea0aa42e28771289634d49f1872104e20dd416e88031fbe07a4084815525c613942178495208a114c1f383f30dfa010481f42dd9f7220b416e8fc890b7019c07a898f030a1d641148ad110b62642572c593252d263e85282bd04520b9c154944b0e4243d4852898f05bb00f405242d985ba1b4c16c499993324692568c2e727260aa24e0c08f079a057c15c93f9074607624ccc99920590b5602980ef05aa074c05849999382266254cc0ef26e12a4e24e92e2951f00ac08b836d04d11dee23f93370ef5271618680dc938301240778408933302cc8f5822905ce0aa495a877d063e019c07780931323496432481e524b5263e0db90f493174eb403a442380ea1c3c38a80c30eae108c0ce4925844e00e4490c2a929da01d247ec03f044e23ce05294230551230e04782bb044e057a0dcc03f044e0aa4a258721037121e63d983d290730fe41fb868690630b5c9b8482b861a0f22414c78f0f0920863ae8770872306d41c8480781ca00fc1608806903303f426341b9837202920f7c05103dd1e8e15692b50f4520560b087cd8d5e0e2a1c8c105091102ce8f580b306ea1f34918916d24120bc41ca8229055a1dc49f1827087130e2433c83908f9b1f34909427584ea4ebc21947cda3d60ba40598375045211fc3b192b5055a1f3491e43bf83e60efa408c1ed2675057e173815e900f022c9bf480580c64c8a400c69727f518be17b862e89130bc424447fb85ea54023fcc49927310a9e03682a68fef022c7d047f585de4d2a03cc05f00f101d602f807480f7017c03d407780be01da0cdc08d033509c603182708153022c05442a9811e0aa20cec08d0339068604681a0886b019421a443380ca10ca052c08b014910c60328430886f019421b419f811a067a13bc06304ed09d6031827482af01840ab415580c205520a9c06102a511f6048847c814f022c05340ab811602aa156c08f0559120604884808fdf20843f747d590421f523c9c8210f251d0e41087428fcf20843f346f790321bda3f8c8190fe91d7640c875c8e67206439947c79052525a377c8290ddd1ed641487c68f671ed43d947a18f6a1e823c6c7b50f191de63da87788fdb204440047e990221fc23f0c8110fd1199e41886668fbf20c43fd47a990621fb226cc7a909b11f763d487f88fb7) (ReplayFast.packedGroup 6 0xf343b892b727c6067a2abc2ef2162473c937803f057e18843fa85af0b96498c2319266832f1bd40cb83e28a9f0f5c10c438787fe0ff43434273874e0daa04ec0f70096216a000d21322e2000413980e1214a000413980e7013a07bc8d240bb832e48f204ec00104e647ac02080bb01ce469487a82ff01260a9c05f83d70e6e1c3c01b807b08aa001404e91371ee2493c1e18459070e0e0c923848980aa109641c84168177000413980bb017e47ac87a8105006e48f41148063072a0ab43b893ad27c61bdc03d8a6907ce115421285c5249e0f6e252844c84e709cc8b843258b5e1882139c00123d601041398325268a0efe85280e323490c9681680df017e0bfc114932d05720aa43b893e308fe0dd419783c284e700048f5827307b60efc2a7832509123ee40718ffe8913012c244454f87b609cc8f58001205a014491e8489845202fc1ca8489055a04043b893e3017e037c23f8a6906ea04b42e2817b010e058c2cd843925410efe139804123d600041df902d017e061414684232162473c937803f057e18842d7872b24c5108e1148395055a1dc49f1819f08fe0dd440143bf8242073c1df43db84e604848f5804107b6155c852800104e6037c0d6820087b706b41dfc3db20590c9685880e3235509ce8f580410002037c05f827313810b7691e8229032109ce39f902d035a153c13992b7079a2df437a90b084e708a413990a527f20ae41548771247a0c9489b4273a0723f7c1bb877a833719d435f400b86a60daa000d21323d60104000800b22e209cc0f082ff03360b74840803500ea1c3c9a894f308fd0b7616e819b84e6066c0f082ff05de51b4387873707ae4692139c273077e1d6438a87570e224ef485291a5006a06c457743bf84e60b7617f82ef07ae1fda139c2dd05de09cc387822927b60aa415c91a5077e108c87a43bf81e20e46028937085bb0bfc17783d7106209cea36819b905647220cac5870441002e8b8800123d6010400580f101f648f41df82ef04520e5416e82ac83230e44852400b800247ac1778229008209cc0cd81eb077e002c858803500ea1c3c388935127b64cc423f82ad06ea06440ca8803025e43f2005c1eb077e0bbc114800b261e43f4082803700ea1c3c38893db26620ab40c8812e833701048f5800104e60bbc114808f00c6066c16e82ad072a42c401a80750e1e1c4438a93510f8e4cc43ab847f14d212541ba873b21fa200c8d581b1040615ec265865724e2172493742dd85de023c0318771256a4eb49f1943f00ea01f45348495007600d422a84290b8a42cc16e90b4833701048f58001033648f2211c105006e06bc211419b85de08a40478063072a066c15681ad0ee24ad49b993ad27c650fca36807500fa29a424a803b08aa10a42e291d105ba474a39dc105036a04ba37ac22907c60dd4852880307230e4487a427385de08a437a913f072a066c15681ad0ee24eb4a368075223a00d413946f585de1cf499a8377247909ce9b9906680170ae41668925239d00068f58041000245c400580f72059002e81682730015163e9b6875084e709cc177874d03624692139c2ef07ae09cc95b81ad0e9909ce1eb82ef04e623f404e873a84e706b40da8219030a43d2005d345214a019c049800b03c207b419091b28017019c17f809305de08a4031800b035a4694177808f00c6037424a8273079a4d02139c2ef0452023c03193b727c6163a04ec3d705fe0f0c1ba877a8017019c047809327f2037415c849527d9000602080ff22e247ac17782290082027413983bf0aae1d7481c8fff072a122400586f500021c6c577475d85de1d3647e828d23911cee146911c8aaf026c1778229035a06c43a48fff2356012c1ca82ad0ee234d43ae8557222e1d340bd828d027e46441af803f057e0922139c2ef0452153c1399039072a0e4406382ad1f923f7c3b887fb100509ce91e82ef04520e5424482ad02021dc49f1819f04e61cea2a7c09b05de08a40d681b507b640e44168395055a1dc43b98d350f4e155c3df8fdf02f208621edd23d05de08a41ca82ad0ee21dcc9f187a7033e4adc3df90f4833f065c23f409da3d60bbc114808f00c601041ed809d077e2d9c81c8fb91ffe0e5406380930dea0ab47ef82030ee64ad4034857b26ce50fc0cf84950a3e153c82592c701ba4114180849f209d2d9e85291eb247a01241778229072a122406382ad020a1dc49f1913721ea05ec0438a6908ce166a04ec3db23d60bbc114809d20723ee41ca8489018e0ab40828fdf0ee63f240bc87a7039e1efc10c409d87b647ac1778229013a42c41ca8489018e0ab408090670ee21cec3fdd3e304e502761ed91eb013a2d9c3fd409d87b647ac04e8b67839e270691e82290c6b122408290f487b747ac1778229011e018c1ed8b67077e18d481c8fb9072a270231ad0a5035a18d25f4c2ef2392496492385af008e18825bec32f27f12d9e1ed81ad23d60bbc114808f00c61fec81c8fb9072a07ac4e0c093055a1dc495a8d35287e155c24a8fdf109301a406e47fba3d60bbc114808f00c6010403387fb21620e540f582ad0ee24ad469a943f0aae1254833817f109203723fdc2ef04524fe415c82a90ee234d419792b7247a155c89b473d83d607a489f43db835a47ac020809d205a0efc18082ef0452023c03183db216242f43a483950096)) (q (ReplayFast.packedGroup 6 0x3bb60698027050a266e35286be90cb025c04a9173247e0eec1ca886502a244aa4c3ceed130e154c4cd4eed8a9a15644d24eeb82a244e2771c4e501aa3b8c2b8809510ea25844ae81930a9a45ca771c4e51dc63ba637286be9dc7035404c80950cee15dc29d4edb842a0f9276bced71db63b8643a854712893b7e94786da9dbb0eec62f4edb9d5e258276cc60f0da93b5e2a288d10132025443a8ed70a7a21444ae928b1d3614dc29c881b12b6152c26887d325a13b5e04980951d213a1686d90cf0362415a4a4c5470a822522741cea91d060e547424ed58fc21e2a769c25b05b13aee1d08093012e0cd475d4ecf868a04a41b14ecd812602540ee4eaf8746024c04a8eae9d970eec94a4e85812602547428e829d930afc15d909c9d8f20743c394149d8b421c15e91c29d8716542d94ea9812e3aa476181b1036a4362761cea90126025c82a81af20f13ad60698099079602d2757c21103b53ab643a8851025222aa5a4c6a316913a167428377218244340dd905e9d0b024c04a914d219606ec8354e7f804a059c3b68e7f1d5e3ab474285411d693af6383864a9d77184416f4eb9853e0e74304879f8fda1e7a75ac50b10fd3abe0128e9b02cd3ab628589969d53024c04b809520da453c0dd90cc9d273a4c47383b111913a4e1d783bb1255155e24b85569d07024c04a8e819d023a0a73fce7f004a1db4749818102fa3a1475488749d2700940b38e9b1cfe052c46a834b1d263a9634b8ea49d033a0486e81b520f93aae96a88349d073a0c8a94ea39d460df2754c1931d4f024c04a915120de06ec8674ea586fa1ae4751c70b104d3a8614683e48f4f1a343d34e9d8c3645f274dc099012a3a6626d85389d270eec4cd4e85804a3a143b64e918746082c0ed4e8d84160f7a745c093012a08340ed4e898d2e0d2c1d792de9d0f024c04a81da9cff00943b68e7f10da3a16049809502fa06040eb4e7f804a1db40b385051cfd30de1d08c369d0743440dd90709d0306bc0d890589cff151447b42398aa223d211bc23704721a1a73ec6f107524d6273dc49707de10dcab684809cef160c2bb4e7581fe132a739c09109321f1a736c13b06e50b2607882c926e139ae34c86da9ccf12942644e65a15200f487c4e638f5a1ebc3c3881f2511398602680869adb17e42fa8d6c9acb17bc2f985eb1ac920be417881a9cbf165494b4e5d8fca1ada2dac5950b69396e29f8d889cb31934716c70710450e0639e928a86f30de433083809c3b14b423e4e1b80ae051270cc5d905091c7e4c5871e9c2f50dc0524e15812e0c1406e4e138de61c42700c0612aa537f607a818b010d35762d286ad0d0d19f6173831b0cfa50c26acc2e7044e0aec1544d31893e171c2194d1fa6fa0c7a665c4f7199304540b34cc789e2330e258845096fb12ac5be4cc186a60e9c1b642d385a63296078937098e7160c29a4c63867e1eba62fc29f0c36488262cc3bb25ed30f62c985b28f5317443d487e2986f0cbc1f24c1582720db2605c25706d52fde35492e697db136c29a4149821e06920a1c149002e050a5f4c61b0db52df61fd844c883f1b8436a4415882a006c20f4b6780aa2bbe1fa841695a31e341b049c184c60dc2492c15b11fb1abc27f485b8d5e0e32418c6e906761972416c39f04be0dca3fdc6e70da91fde1a283b706f91efe34085bd0b76016c1fb84168f4f0e7c36a47a386a60dba3bdc39f06d91dce30d860a8ec308441ef475d8b4216ea3acc6e906760f923a8c81d0d711d3637486d48e93168c2d080308e7f1ae439ed41f07a51cee1a3839c8e6f08b415846ff8122023c2cd46f5903e1ffa31ac32f07b9183640f86b88b371654306458781e601549ac456fa77a1ef22abc3ef08b6153e219846d902601e2211c0fd05f1055e03084e70ff24b040ab43bf807603a422e8078877b00ec22c8433102601da192c3251ffe0384840432581ce038c7dc42dd8ade0ab626d8532845f04540d2419f81a2033c32040c9814a0324101411b823606920c8c687045e00c42d0826882bf136c2b48532825b043c0e181a4813b0aec1138ad080030004909404180aa4dc2000c001008247ac0af80df013a039c07091a522e205a409690a5261e073c02882d1032104b60b49345247a04b49c3409d813a057c000902d08e2037c0b4808700920efa0cbc82b0529057e0cf819723d60bbc031808f000205a4156832505ba04343b6816124ae46941ba84f703ce057a192c16928920b768d2816f226d0ab687a81712349067e8b88041000247ac0cf82ad05de08a41eb854f24790646166846c825b08a40968190855b03ec0b49386833f4d14114923d032205a491e812d045203ec10c81ad0c6904b611482ef072a0ab43b987a703d60f341de8375025a43d43b68105002e1d820cbc09d205a010400091eb01ee065c0b4804b0acd065e8b8828d01ee0bbc0cb87490845065e0b480490acd02768f5800100820b7481691eb000205a4020828d25861cac233809d039e065c2ab819f17d2457415f9074832f03ec0b482ff07ae088425e834105721bfa04ec28d05de02740cb907522ba45fc8c3803f057e0c9216ed02d22e205a416e81ad268a270216ec0fb04320f5c5be82dc8a9f0e543d187be8847429447e91c8833f0bbc2114197a5860a3407d809d032e153c2ab419785de08a41ca8197055a) (q (ReplayFast.packedGroup 6 0x1b6a87ad0ef21f61b5c87b50ed8c3e39aa874c3b127b122867c588a0a1c31bd478650dd84b6170a86cc25b05c524be7c5892e99ab0c1c32e446388c60a4a667cccf0c4e335286ac61b1d9543461dd9405218b50a436d4f59860e1902787c5e91eb1316634e8c588193038c064472184ba1c82547c10d151d1ea62f487a89d9317ac787412381c6048a762cec91d893e66253857682af07c40ab40a9807e02a27c9c0631f3106860f681a09adb17ac6b64f6385fe559a3fcc0650ff13be601e8f929de71ba47b14c15874e3052778c5e9187938661858e189dcf0edc9704e7d81e639f2772c08d0d8202447798db11de2023c773943d1dca534c77c867b0ce643124a3c3a5128d433609c8cc0a1970234047873aa18b17342f3896aa183207c35b50bd8dea1ae285cc6830bc542ce3288e2d0d7542c6342838ea13b03cc05b4277845209da848c5f50bde335a845d25924be181490b469f8d3e1a5434d8e4c9c6b28a42a089dc9adf17dc2f885fb1c6935ae6b58d710c3235da6b5c61f0c3635aa6b3c59f0bb935962f485f70bea35ba6b0cd671aca3582297c11d0a5d42060c1907d88e203b2138c22505ea09c283cc04b021a05ec0a050758d0e20e4839c5a7006141c634892910db1133e1f98990846708cc267506d895a14c42ba4fa387521b9c7d1463d84560a1231dc63b01b618f2833c61f0db620d43c987ef06f6198c2e847a98b2630f430f87a89e1f1a4c2c98f0f0d6d19be337866909fd417e29a95428e1b1c3436c4123807a048a82ec7630c4541660f180eb1c0110260f180e7006e102282ac1f109ce0552827c5230339054e0f88152a07f074c36a4ff588ba3e327f3c1e301ce10224c5c98b0ea93f5e2c486d49f2706ec7c94f99811e08a43794f9381c6029a399c7330e95048e0dd8122816700f407180b29f173e2c7c9806d00ce3e648154fc19c5a192a204c16f081201d2054c2c101513efe3078f029f63208c35d4f8b9f2601b47c54fad853e49a23edc61f076e39aa38fc16f0e3d15963a087db0ac93eae33c84fe8e3f039c38f4fa784522012534c2ef14d13e96417932a9f47184436a4fa1a7a24b627cfc0090e493e76204946c9f3340c422b90289f2b20743c392d89f2711540118013082d1c7e0d8871e8bcb167c2de43658f0e0d922f0c5e50cea17827c8d13302de46827c5cf8b08ba11649294f8ba48a116c9254f878cb20a5a7c2d211057a48a238fc0350e3e029a059c1bb01653e0e7c19155036a41fa7c1c1bb035e41ca7c0c6910db13dfeab6847c9eeb0ec49794f7387de11f27b8c14703193dbe3c383609ecb3d947e08fad03623efa7b2cf651f6606d47f34f65837606bc7d8454f848616da059c0a7016604ba007c7890e5d000e00780030a9d3d8e1d0833507c9255e034806712ad3d860a7814d268d3d7e3548ee89ebb184c36a4f5ba8da1c3c13787c6931f0d144c743bd87d20ef27accad118793d56a38831e937f19042f24957923a255c7e2806900ce25fe0b58fd692af01a448e80671ff5247648e816f02e2431248ed0db02da444a485c91d121605a428b86a701b2033435f86e1099924764ab890b01b2141c2bb89bf00da01ac0338f531eb625fc48e8657052d25fe06c857700d225fa4abc90b01b2141c2bb806912ae3d4c7ad897f91b23bac4bf49bf80d647b24abc0d901ae01b403585c50c86247490091f90b8e480a48ec91d24f6172493e491d8b961734942490b909a3d4c4668f5b1ea6036428585770a26035c7aa8f59079248fc48e890b0856255a485c93d076e242a48ec91d076e26fa7adc0d901ae01b403586a50d7e179437086409eb3036428585771eaa3ba435289571eb210ac4b44f598a2624ba7aac06d24a13d4e06b806b00d20e243548ee9078d3d3e1e88f4d8f6620ea453c8a710993d2e036806900ce44d4815816f23453d26035806906a60e3a7a2c06d00d63d0e2cf85e29e7f07a40f592de9e7b060c0b04f39844a0bdc31140ed809203b40434f378462113279ac60511fd3cce184954a8a5f14bc97e41a18a5a0682796c4dd1e4f100c343417982f2058213bc2ef04ed3c9639e86ba9e4712bc20184869e3f372c29f8d8a9e33063c23985369e2f1f7c3c24f13831e0e62788cbcd158204a451548a790e204a44534f0f903a12fc2d84f0d8d261ad2785c6af0d0d3c262ca85b096fb136c2998b7d09fd3c1e20585f90b610e4636981db07220762781c59f0b753c062de85bb00b62bba77ec6190b32181a77dc411082600c20d3c017034d3bde1db83d29deb015405c4eef87ba0c443264eeda016479c22c91e8901b1f9c4064ed78d4a3ba2741c5950b662b4656887ea929b234442549478126025c309826305c123460498097065e221e12b82d890f7095c1b9484b909623b2432d21721520af4916484b91a2219476b88870a063abc73f884b10ee21ec14f80970a2221040a891249097140c73f8e8303260254049906f0146025c288894d128e212c14f8151221d3a0e3758eed1d5e009400a85110282257473f80d30132025429b83cb0b063a0a76bc8651d5e3b5c44d887f12a6028c777829f13913bbe04980972125219676b886512ed2586160909290cb25844328e9b0a7a2572432c95b10ca152c4c38ee38132025429b48659dc623441d184e50dca39fc06a80d3079615dc1ef820b10c9) (ReplayFast.packedGroup 6 0x198c76f53ed8d5a177a9f5c3b707a14fa626e8f2d08094f9e06793709cb700540a28ecc8ef3396c6e442c58ef20b127a6cf4d0db54f961db887990f246429f0d2b91b994c8ea8f9322a7bf150c61953dd8bf22e929edc6ab0d0e41ce2d29072a6d7169c9b552f3a5e600c2275c7d709d54f663559074905f1a444174edf9dbe16ca948c6e925211836a0b860d10692b4656885b4a7ab093c12e8030a79f1ab414085a50876178a9e6c43f0bc54f2611e8daaa78f0c3418485e0a5eb150c6c752898d5e4bd27d8c4dd1ab91c6e3da871a9dbf1f847d847518d2e1d4224dc49b08f9202676f88088f9f0edc30d92888ac311d43e78560a25f07740c381da9c5344bc7148e2ea747090c9d153c5831e07629ddc53d16994ee677392dd24c54ed62a88553146d48de30d8317246d43de87b93b38b2a18223bcc7790fd54ebe1a293ab84863a0a631cc6306c54ea600c802b02894e9e2a18d84a74b17b461e53a3868a3c3a9d0cc45145605446dc539d8c2a1b529cdc0d10aed4a4e94986b8a733137412a539784be16fa9cac4dd0d0d4e4e30d8fc084cf04f41338370a7231afc3538516a71f11bc14a538b8c36441a9c4ca99270f01540ee53858c3646429c1c3170c994e0620985bea6ff19dc29c4e298c3238a29bec543178137666ec85431b194dee2568486a6f3136c70653758a8636229b7c61b062e3f029b0c59f26c14dae13d85e2a6cb167c2df53618882478a9adc6ad26b54d7e30785e4a6bb183c2e1535b8882178a54cc1d9153207729abc61b0c954d5600c802f082d4d4e0278292a69f34e42a18d46a69709842e153458b32189c30450678d3a419a9a1c78f04d64d061a2869706f54cf62568576a67714f46e553398d221a5c3498c70a66f168c12885c0a66b12b498a53338b32186430453318bc6177413f8640a65b033406c84caa5031544313847725014ca69b881dea64b032c1108e86a64736c46cc4a21947e11dc51040ef83b207740778220a63b0bec158531b84c216fa98cc12f2666080a98ac3f5090d4c4e34892eea623186c7c0530fa2f2121a986c6cb0d7d4c2e10783e0a6131ab4140859f0bbd4c1e307841e9e9f3d3c36d5305904617ec75e52f78ab23e027e0ce5926553dbe30f85ef0c9538362f185df0966112a705cfc126552d9614485e0968f2d9429f8b469b43090c2fa8d738d2236826b1cd730bea17ec6b14d739c7217e46b94da1a6564a5c40e86631edd36663b684fe95b32b642a1853d1b312b66705853f1b412ad656c85450a862ad256ccda10a8e2b626d1c12903f61e226cdcd9b0a7e14f46d14d9b9c1a150c6cd52f38d5a169c3434da59b4a430629e85431b39383e1a292ee9b4b369429f8e0e9b5b016420c4d9f8be6430492d4d018b4609442de4adb8d561a1a56bc27b0b4e08ea558cab1156e150c56d4ab18a8e15146d14a9b95ae150c2a28ab0952b2a54680854715352a562a1854515292b5e6cf854715ad2b766d68da50a8e2b726d6c5430a8a2ae25e1ce250fff150c6d647ef8ffe1fbc2e84a7394e629de5e1854714ed29ce2a1854514e545e63079178a5d7189c92d93251cd54b7e620853d18854b6e29f8aac9b8730cc29f8c40957f370c29e8541157d370e6e1854515791c1638286b6a55f183c95752d58a7e33f2968cdc70a7e361a965cdcf0a7e363a964cdc50a7e3612963c24325830edc4c752bd9cba3c2295cc53f1b19360e95c853f0a7a360a95dcd870a86374a95ccd810a86370a870d25b0bd6438295bcbc90a7e2f02959c05b08354abe8bc848a8db3189c34c86d88ea30d1440b8750a54719a433685dca543151c5a1529f9782151c53a529d8fa21f0a94cc5530db1173e2cc86270b9d4a4619d83dca5133d3c8c852878d5a0e3a942c59f0d5a480a93ec24323a7474c9454bb1868a502a2aac33d0aa92eae5d58bb0a4f71aa435f52718a8e361205cc0530171499e1219263868a0d82793c4011e4d496e2cc86270c0d495e25780dca4a3493c5568543157d493e2a285471b05491e56485471b1948c667e8547152d48a619982daa4130c4416d52038502178a900c01b26b147ee19991dc9757189c5d54789876e1e228fcc4030b5147ce2518486a3c71aac2ee44ab87f612ac243487990f220ea8eec25b05b5474e1a2941aa3a31cbc1b1834518010d961b286b8977717d42fc8bba955717d42fc8aaaa39317d42fb8d74a3871e74306c6910c191f9e3ff87e71e110e061d7838092733e2c49c51b3876e0e028d5c02b005a0adc06d9542a34b00b400d8144a3431a2437186d4a33b1374018519b86220f528cbd43b0d71464634e83b70db5461e14085e0a30b4b6c575518187624cac96b8aeaa2ff1cbc975932aa2f3100c1fa85baa17b1a4c85e8efca2e317bc786516d8bf61ad28b4c61f0bde4a528b1c1150351457607e84cca2af506c35d47898f124b628aac4af0c81430634890c10ffd454e2cf914ca29f1ff4405864aa1b30cbc86c513fa27e37ba8a6c6a50bb944fe30f8de6a26f054489e512f8c36189c713512b8c36189c6f4436586ca2072894c4df0d0d448e26f815d11f944763139294a22f15448fa51118ab248fa20fc689083d443e33486d4a21b1cec96d9414a20f18646f6482f905e1ae22e7c42b0b9d43f630d85f520e143ee30d92949f2b3e5494547738ee6186c87bc7ed106e)))) (q (q (ReplayFast.packedGroup 6 0xa64115830b0b720d7432285d70d0d31f61d1821103bd2e1e345860f066e1b9c27c940129461b1c32e8db50f7e2e1c02c8417005e16841ae868718fa14143584c7d8bae2eae0c48296970f0cdca00820d14bb36d40eb92fd141715fca4b49f9a5964f849728cd1103a2e1c492c3b707622fe21ead2cb27c24b9440e88270f0e1ecc1ea8ba7282a31f227cc33706760cf427c832b282e27e420b8029124927e600a892489f30cf4195833b066e36d430787bf0d1652c411e82610b7209441468287082e3c041ae8f9f0052008c1f9868700820c4427c85e10c6e037227ccdb50d62141427c94a50b1627de0eb897f031e27dc5d58a0b14ba27c46ff89f897574b9440e8827170e1ecc1e893eb13f70ec44fd49258976037219bcdb50c1e1a2c19b947527b24854a4786cd124a0344a008819295a077c0ed823d02424bf4a4b854b1bb637649a7869117560d942f994bc924b183c19b93d90f7e52b41309139124952e613e8644a95b183ca3a948f0d861a2ca5c85bca7b30cdc19e804127b151d630785e50b3e0a0449c826128e94f66195833b27b20a1c28e8515078e51129ecc32b067a0cec6da860f0f7e1a2c2de867b0d0619d42128015002601649ec851502b6529e1e3885aa7b30374a5694a6866f36d430787bf0d160cdc90a83c5297608f413085b904a2228420b8f0106ba00a405a94bf27b23e64a4b8d82a97f183c19b94bb0b723c043df868b242a0f1405a8db504a20d7434386b11b0613cca4b54bda6fa2f7aa5dc68b0c1e16f433d94b98d0619d4212804f053152de06d84c6a42b0e8c3749215041e03cca1743379b6a183c3df868b067a0caca58823d04c216e4128828d1142105c780835d066e00a441c94b727b21452a5bc8a10d62360ca59c2dd01b952c6195860f0d1617942de867b0d0619d42d18425050a013c14a54af8a66360aa56d1390a66128c26349398d5a178a450c8a112723e2c8e988ca84a7168c12985bca957077c0ed810f1c3552a6a1a8818a94f50d4a1154a580b2051269bce9b194e00c263ccc791a6d528e373820d285d52862d192f4a72b13742024e058d5e4e5234fc69f1c0952661d381df03b604d4a4c549f86a63572161c29f05853fee2b48bec9e2f472c85482bf242d25fe48e8ffb12fe3f12381cf170c1119ae381866aa93b4f0405a4cbf85760f42650cca1197e14fc6514ca18a7a150c650549b85762baa894c6ab2251526604a8030a9131b340ef52f58c1e16f2902c13700b9258690289612375493691c92490dae4932762cec5240e425416091bc9bb74bd46ed52af813252228bcd2af22f24deca4bc60f0f7e14cc251930ea92b1b3432e4b01876e0ec45804b9587620e625c3c79b0f0e2e54a029415170d2e565ca91d317e5524e2a18cfca6f319dc9bc54138346504a159c2fb05653c2e26d8f0aa85f50bc36a5491853e0e5aa47d21528a21972a46d22721420b048e3548b80b616ea116c22d0569381e08a876c93ef282452d89f713de37fe14f910c9b2b37fc6ca8e06a85f50bc0ed548987ea00c2a43c48b0b420fd42e0548582060552a41c33505c5520618683ca860b0c1415b4beb97d62bf2a3fd545016951e60b0838ea7331a2ca3c868b28ba4e62a3ec6810a7114ae3cd88170a560e6299ed33d0a7133b618686448fef1a743fb4c7999da0ebc63c547b87620f4aa3cc3531e15205640a8388994f138c0d18bad26f614e25d5cca717552eb62998535090e068c1184829a4c620a43fb4bab8d761c3440e8bab0f0e50545d65215a42a1972751c6911d464b92610c6ad22e61a1a604cc09184151de17e85dea8e70ec45fa5471875e33a23efc7df0c1151be1f99454a8d70ebc14f8c74a8d334441d88cb6a8cb0e3ca31c1190d0d518606783c697d72e8414f8beaa8bb1abc894545b8b7a1a0c1b554598b7a1a0c2d085a306e2515e09a8030a8ab0d541ab8030a2e70d648b9541780d6035ca0b545389f213bc3435451819e034432252158952131a492c41707e624928b9c35b006144e625384c6818f48548f6913922e6031c91f52939fc6139c82351758dce1fec32e92fb016933463489292991745d490c91f12486031c89e470d8d221c32610cc8b07763082667c3c70715329e8388fa50762329c2a18cce975b32243138c8697572eac5d64ccf999e3342653d53b194d137e35784df06b61a1aa26d2fd03b9512665c941517ad51160ad8388a88704e41b949258a3a249428a544187620edc5fd53b587620e5a522c3af141528e69da8a450ab228e2524ca490a9a290aa1dd23d0a5a45ba641cc7f07763042604c3b70762302236fc3b1072e50a436f4c7d990614fc63e54398f2620d2a1bc6a9284d044608881130d0d50d60688220a8571a942f1542786b60e2a104c20901b950960ee912f1c35508e97e81d6a30b50541d89184a8433b1c995541d876243b2a0bc069078e0e22a09c4e30a6938163498e04a81f096c170540d8c360edc94a5409897e3c2272dc0251cb52ce635585de966b2cd429f8b389e0f16547834e098d221a547044c778d221a5c63b540799920762a01c61f24bd50060798040a7fb18548d04b31975e090c5984bef87e6113a5decbef0bee2ef29fdc5950c0d4fde14b8e6105214fd62f68e4a9b2b11dc6ca53f3a6721ad29f8c6eb0c2a1e9a6b9c2431ae54fbe1219157a2ae) (q (ReplayFast.packedGroup 6 0xddc9205209875e49a41e8829b241154be18892b4aa5b208c35b546d81d251b2a95c61304c61792a94c6b30a39549e12d8be58c2616f24fbc9f700612e7e01a94b495f72bec5cf829f17c9549602f80e905ce11d2a91c6d303b51b7636086d489d71a6c27586dcaa4314fc55753198206078c98c55198d224af28a8c3bb06960e5a837d51922a241baa8fc10f022614d2a8ec097060e3c02a8dc1d71cfa0762a8cc1bb20dd41ae0dd81af20d534be91d85cb23c9321e355936b29c200c260dcd2f190e0eec60d528381c201e293cc307056d47fe25284508f3349a41d78798a3fb0a0414845b1881616c23eac7930faa0df433284eca3ef434c8fe92770b9a4a0a869d0d323ee171c8ff50d38b96172493c505ba0b6437c0d890d2a0df41ec0d7906ea2a306d48a85159837606d48ac4e2d9c5a1942845c5e92115545e4d7889b048622f2a8ac30d0c811e063ab8780aa274d340ce5511806a0292533c53f14cd262e01a898aaa1f04240ce51098746076a103c98b040d440e88484e72205543628f81a8aa170af4173831aaa1303fc26444cf88be133aa83c3ef092e10caa81c03500ed4c562519314aa0311cc299439986960e6241fc957107d53fe1c283028cfb089c15d867ca9fb04540b054fb8096051299ad37b0a7214d499a85be80c30184031837ea0bb3e4c82e54f987420cbc1ee86cb05b553de076828e8ed318443b454f59a6a1bdc26a9484a9e704340b14f5581d23d5403c54f184160e8c3ac54ef847a474aa76c6370bbd53ae12f94eb06d61b4c366819b0b7953ae33c86830d7e1b2c2de54e9876e3342a73c5e108ce0a5aa72c25f0b3e538e1b586d30b7953862d284470bc54dee34085350a72100c9bd549f8d1a527aa6fc61f0bde3b2a777c61f187a1be425f83ad10163bba91ac40b101b192c40685b0a44749ac91a90b7055e0af491154dd875a09ac1c554db8fd220daa6cc39f0015535e1cf945b84be002aa1fc33b0dd24d7c32e84a90c8a0c2c14846f9a1da1be477852b58b2a1f843f6945b0b65453e1d083350dd20f82303d14f0c0d3aae34e88288e5b17342e4925283571a7475592e081570fbc24b8065012207a4396943f03564ad49de847d2862064c05554d587d6011c37d54b580be52d238fc037020a06bc073819d0e3e01da17cc0f900ce0be2a69c49707de10c2a68c10503c20672a66c47101f2532e2bf9138a99303cc25193590036550aa60d4c10f59531e34a92f0a98b01b403585e0a9870d1c9894f1386963c4aa60c79b297952fe359851890e315144384c39868a30e2a5ec347073152ee431855310a552c6469855311c925064af8543128138b671686b6a95b47a4a54c4e723d940060b6816b2001528e0358069292f1a0c33a838ea91f0d1c33347e5987a1f947864e139c2601e2a2ec34b075e0deaa2dd3b3047a0a6c16d54438c221ba419a865ca8574d64171542592721a0c1c954178d5a3d2238ec59f00da01aca154271844a1c7413850d9874243623d4c6990f514c3e0b5930ea7b30e9ca215337873e1d62133c3a704cd4c6e30990dc8153039405442538c26094a0bcc10d02f13d6e0318f5a9ec301847b04f3f83c23cfa408c08d10213e760738f9ca61f078ca4252f9a8aa305296ac0591b6a0502926c04b010d302e1d28c0aa42b16ec6808efaa2f30e9436a4f9f80b2105a7a2c35706d93c0607e93fe8e7b1cf435b4dff868e30e609492ee950b2a142a38c3898c7318ca3d4ccf86b60d643568f450b3e4f3c77d931b22e52eb602a805903ad031e30780c7074e097ca2d4a5d87623d3a4fcc095013214e24fbd17328b9228604a8099090a3b8a0acc159071d1226224863723c5031e307868b018e0ea412d83330b8616f4171867b0d0619d424445d78d5a0a0470643d5874608443ac4337a5aa34120e3c5c30b7a168420b419183ae33240c641318d0619d41c640c78c1e1a2c3df8337266e4d2c7df85c30b761a0c33a85a1018e0f5409886e70cba12ec3228ced25f104c6307833726963efc06386f10d16170c2dd867b038e523c3668131295252aa098c60f066e3efc063948f0d9a1a2c3df93372696170c2dd85a107aa19ec0e386750d06505c0c881310062025404994248323505c3668ecd0322056427cc38f071a0f6e13e83c687ab19ec0e386750d0608f427c86e70cba185ca2884bb0de2191406980d70616064465393f7041a04c40eb818f13f1071e1d186e90ff6523a063c60f066e16ec33a86830b860cec1958287199e183c19b85bb0cf61a2c3df933726963efc2e1823d0b420c4419d84f90ff6031c19e9371051a19d40e38145021a146c1ed857f09fd071e2eb81c707a91c7e9a6871087ab07d428d8ffb07a9175e0eb8e0713ed031e30783370b860a1c195833b0b7619d43418ccf0c1e0cdc9a5833d26e2170c143828d06560cec2dd85a10cf608f499b82b51f7e1efc0d6868b078a13e43fd820d0bae04c40e58231261e191429c816902fa15fc64580c72596493436b9131233e4284813923d22de124438f45d7841a075c0c68505199113e64508d83194e2eb469b82310aed0cde3078db5066e1b9c27c865d0976175ca3a864504fa297402c8bab0289297619b858b066e500452e4b8783060e222ebc3370dce183c27c9401097619748bc8db50f7e1a2c5c394a50e5631f41e280b5052e) (ReplayFast.packedGroup 6 0x481a21bc157113655dc49489c911c6025c21b89bd0b3e17842f18e7f120a185c355834b075e0a7c4ea89852436449c27386de82af024c04b8ed2807f034c0138157129e26344d788e3007e26f414285e9139e16d4ab08437925210dc69745b5939e034c1e18ebb1ec110de1d78904807f24ec012876d131a21844718099012617147d7843706220a3414580bb2aee24a448283af0f3248ec89890a123ca471c1f7814d007d10de4c689af12763ebc4cb89cf0b8a00943b688e30132024c04b80951faa0ae416c8905047a0a2412b834b017655dc45e892906c20ebc3c5923b22de428490691e50fc214a421b85b50fe93f56471889b120a212c49483af062e489a7e8c32f10953d860698fd0927726344d78f61137a021449d85f7139e3ebc4cb4fd190960f0a7d7c0d30795265e04b88e30126558449489d5076e265c145828905b23b1444d49978d3a0edc4e485950bc2185c4829191069620cc3cd87fd102e0e649fd852909a227e44cb4f7f8cf242e27b0c5ed010a24ea4c6c98d010a144406a80cb098d263600a80cb0acd262604c809526fd252e24285371295253e4bb8bf70d5203540698099012a49ec36186e30c82121429b8f61129726344c4894b0bd2253a4c4c099131227444d189c7250226524c4c5e9133a14f44c4498d933e14f44c64f6185020e1279ac6451cf7189c910491b81a60f1a47cc28912c109de04b809520120e547f441579cf6055c06a80d30132025c47c89bd138623ec7af83c7123e0ec481c8bf70c8609dc4d948f99cf6055c81585c711f217a44bb8f5f17ee034c1e380d50c8627444938901076240f247cc0d501a626bc4d888f91ebe0f1c48d83b1207a2fdc3214e7b82ae40ac20d85cb1366034c1e581a08ed7034c06a86448837034c013828501aa025c04a90091fd2106c32183cb201a55842bac3950a7723a446383b71211106e0698027050a026480980970836405c2e389b2834339fc0698027050a035404b8645034209dc20d85cb11b6270c1dd88fa88374024302901684ef406c302903c8343034c0138285013240e47ef901321a60ddc46d415781a6055c0d086ad079506860d08277070b035406989be83430e1420d81a10296055c81580d30a761a0427f83cb17ee026404a8997130a139c82585291fed14ee2f1827782ae034c13b438582ae034c04c80950a7219dc34085e304ef0a041e541a18b8a40ac04c80930052005413b83851f5e3f7c20d851f034210de1f7849708ae12447bf843288370354a82438582ae13d41c244198362080a1c2c0d50132009404a81670af20e14a3e893884ef055c04c8097012a09dc7f5901f1faa4084296841884ef15d413b8099205909de0ab841920560354069802504ee11dc20d81670d5a0e142f0864125ce272220dc41b0833034c1e580d501a6026404a86ad070a178449c86410d0214ec973899684ef40ac1f7849702ae171401284190ed611f43e593b127c610dc21984e508ae059c1ba838504ee403a3b5c3ef092e171401280950836059c73d876b0f8a10cc22b8ff10a5a410220dc3ef092e1714069809509ca10dc3e193271cf60f2a20cd02b07de125c0ab85c5004a025420d841908aa10cc3e193271cf61db42848166883300a400a84189cf70dd41c282771fd214b480a441b87de125c014801508fa1f2c9d8843308aa106a2bac5c5205602640148015012a3f447f08fdf0a5a12741f7857508fa1f2c9d8843308aa115c20d8fda8aeb02647ef80931f5e00a400a8491034310747ed4157aaf655fc79a415581aa15d42818578813f07a408483ef092e139c29681570ff239ec3de87c1269a55ac95f81a1033a11f40aa82a3054a027c0508f609e6b1a9406a802928fe034c04c8093012e025435f8ee90d961b3437186e10c8212148a685e10a6e39fc34084ff2b020a1c16f8f35203640f48128649112d3cd6ac18f35121224ac829d46b11393cd604c80952b0a261c8258ff720a60e5479a5585a8822452ac1c0972031560606980cb0126025c14c82e1068155fe352905caaf72754abd957d8d5a4172abdc8e32af255dc4945579876e409aabbc093012e212c1d0832f0c6a1b2c16f4635874218d282ec2810bc61a0c1c5403f85de08a401f905c912f225c4e3829f120155d61ca9036a09300a400a841ca02341242e49010aae7025c80e8099208a412430289c922a626caa71c6750cf2538aab8c02f005a0d72ab7c25727b1107e308841eaad32a342a28cacaacf069429c55659956150454652358d823312548c5430a8e2a427a6c3a504ae0b6a1b1c5f724690d261d88f4d28f5049e1a4812706c553061d894c128f5558e07a8e60aac33aec425555f842a1452901c66d0cd21104901555d820607c40aa45718a6215c2aadd5370bbd4f4634b93d124c5204e331836080f701ec3dbc81329a51bbe07984a3099110361f686ef00221edc26c853f081955662a38a1eaaaf204c03d5555850a0a3aaa9c2150eb125264a48876aaa31a2c20a473d8d2e1cf2aa7c79b280955366a485f51a9d552e34586892a8d552609086d10d1a3b3475655479bc637d42f48deaaa8b150c6c35541a74e3742a9ec68b2a7a54fe2f785f51bb954f6345953b9bc254e62f58de894970cac13e8296949318e47804a399472292452555358d5a0e4aa99c347053e0e72a98d1ef2276))) (q (ReplayFast.packedGroup 6 0xebc19989cf1392254c2fb875b04920a94441475b935e024c84390490b5e42b2124c0e1006a4a0c388875b049247342ab91ce8eef238c482884b113624a430b89c913aa0a7c8a8942923210b0e48283530502302c2f08939052e0a5444d86170b220c4411e89c905860a7c3ef877690530a0414b47dd806a180c94186df8fba1c621dcc29f0f31022601f808912ed0e161d0884a8543467c0b79130843f05b48774089870a0a8420d80d3012a0f2404488e9125623241dd916e81130e1420d8e7f054201bc0658025002a022435286bf043e1b343719325044204fc753897f1081022620d80d3070a0f24150806f01aa025c0138095050a0a5c14a8311047a0ee404483330c8a02ec2ba85b520a624222dac3b1076e231a2bad1770b964582044c385083601bc0698027050a0a5c1888295047a0ee41e482a101aa190c044890113a243a445c43b9916a16d44e143858542106c002806f01aa034c04c80950d5249ec5fb891b20ba1b2c36686e30c8256042428537070a0ee404488fb138626cc1d88e9c877302544ca890113a2268c2a883b122f502262f485f10112230448489cb13620d1c2cc861904b63ae444e40898132024c0448097012a187c8b5917d230641dc8c482f10772125c0708b9e870b02544958927123e246448b861f0aa2462a150c41b00de034c1c283c7054215d43548bf720ba249c289891f0be224322bac92b11d2034c1e380d51cfe232410f83bb0d4e26242bc89152222245a150c0d3070a106c1e3806f01aa0a842ba889f07621b7c73f821f0d4e26242bc88ad222222ba36fc0d308360f1c3548bf720ba22e428988b50be2228a2bac2a1070a01bc06a80cb0aea2fdc2888513099915d6069841b078e035404c8097004e39fc10f86a50d4e262414286450af20a5c14a8311047a16d405d90d30aea263c8fa852d11a916d647d88db0762263a10fc0cb0126009400a80950d7e1444366912f043e3dc2150c3850836034c1e382a10d522fdc82e89d10a26270c2f8893e8543242402f80990126022404b8e7f11ce0ebc91e923b22624834850845b092e0fbc0f4810901c200d470982a129690e160498025002a02541c285b5028a075a2dac41b271910de1a38c62870b106c06582190709106e0698f5f072b0f2cabb43859d5a0054012813f070a21441ca891303f6436a1c2c015004a04fc4208395070a21b21cac0251ebe1db448e4385812e246c875839521dd027e35292e7070900fe04f803f24f62fdc37180d50196132a13bc909053e272a0d0c8f5053e264a0abc88f0a7a223205dc41b0b92171c8ed403f807e09dc0ab80bb012e27244de889b086e241414f81a0886f00fc13b815711362724482829f2b06024c04b88f88837106c91242778176027c06a80d3012e09dc7af833b065e27244de89050c7e273c44d829f0c32408c912828b0837172c8ef4277807e027c4bb80d30196024c04b927b17ee1b2c366940f068106868ec85cb242102ee04f9285007d027e01f80d501a6027c05d81a1051a0a2c9af82768343167c0d09527109509de32085e08343034c1e1841b11c624a4abc89d4817710dc7b0803f013e09dc06a80d30c8a02ec0d09572886f00fc309809f04ee034c04990d906660f0c05d8437123d09de04980970b6a184c86c952704b619d417086cd0d7e09da2dac28d01a6032c42583410c1e16f433a92e704ef034c1e18027050a238c4948905137a0ebc69741558d0616fa055cf85214502867c1905a813f027c01f81571ec1027e01f80990126022404b80950dbe027c13b883d11c627244948e7f120a05541d78fef20363ed481c90251fb20a8c14f82a501ca125c1f781e9021202ac23a934708ee4d9c050819c84ef00fc04f86df01a6009c2da841b050a247c47481550b9609dc80645b5807e027c06a80d30836191405d84370dc2183c32e40bb81a603543228027050a02ec808443781a6035432289b91386236c4d9861b076e40f220dc0d501a6454c32082398dc2266a0d0c1a1017626ca0aac097012a4074aba8ff28177172c20d409f886e218411c85b51cfe026404b8095112e0ec40aa88dd29d620a4144809f0d7e02ec45b8989053e22bc2949166813f08f404f90e89053024c04b8ec4813f1a741d880990126022411e8289277220a48c2923b214248f4697809e91bb025c46e829f2419055643082390b6a225c1d8815702aa262435f4155813202540aa888d287648fa44bc8e7112e055c44e4897875e272c0498097053e49a484a92070f3a0b0419f91bd24c6097c46045b59d6a035406980990126025c01380950d961b3437186e105be1214320853722a60a1444b88e713a222744e583af062e16d244bc3b1112e24ec4478891222e223244bc097112e26e473d89c692770ec404b831718be48cc4d08551132508e64308eb501aa034c04c8093012e025447f893b0d961b3437186e105be121447b89090c8224044408537047248da49dc861118e034c01386bf12121a941db82851a5e23ea430c6df11d21b7c464815710c1220e249921c90c3220c49180d501a6025c43086e11256249c3208edc90c3248c441829f1246035406980970d7e24ac35283bb1e6a247a36fc093012e212c30983a105bd10de4e488e301a6025c01395771252055c44d8437050a0a249af89cf062e24141d785b5853e) (q (ReplayFast.packedGroup 6 0x1ba41f04f3ba372471c1bb911a9e6f11bc20a4d7d8bee17d46be4f3586720f92798c1e304051c7e0b8871e9dd704a454b403f8dc200fa771c6e5073e0f7a769c5eb0d264f4a762c06d28dd3ae604d82bd12c13aa61c3844a9d4f006401581409d4704f409a90729d3b1a94742c6e30d7d39ee5618a2d02522f3a739c61b276538fe64981ff18f538761d783bb19f537f624c8e1c9af3076c02881d89adf0a7c999479f82264672304c6090f3e0e5a6b6c353293e4bca6b2c1491d31098e3a4826312ed33961c3844e98275104609491d923a35bc67285f90be638ca672cd6f19ca38fa6b0c085053133962d58d6f27e932f60c48860858b0b142d94c798e9216fa631c3af03f61cf260dd2151a021d2477d934a97ff498c96e919082ab05549804b9f8b3e4e0258ac39f29b2015c9744b0386a604ec1b74b0185360e5a522c1fb1e4928168b281b721d5280e1d481d893fb11048c349fb8b4a111c2ee49e38b7a1b4c00549d186a64a224e5c6911b9d271e2208f4293870e9412b800a93832b1c0948bd2937b2af40948bc893730264035830b24ad24a6494909f211a0aec84c49b18d961b4c1ee49af9ebe14624d0c6770d0a0e323f7d25b0b321fba4cbc29f085648423b0c6eb07461d824cac33507b9263e04582e7057a4c5a4c6c611099120362f485931019236e17788da93130e941ab81351381261e3469178930b18642f8864a92ef184c2e0495da5ca553c40e495381d64c5a23dd151280a0aa423d819c929f0eec1a581511d45252e14f915092930eb46684947a80e063249dc6830cea0e2a495c61304b6179248bc169028625fa3a6c3a30e992286075891690eb21d445083b7077628121f0c3a307c1196e025865a925324a490582bf238924a616082bd237d249e18086570681248e378801b23e5247e1cf92e8923b35846b68d651af115c62c18570923313dc0b048e385ce238a48bc2ed276d24560c081609227079c739490981fe24222b8c4ad0ae1243625685312a85176e2ea85db0d0d242618093fe920306049c648ff8036021a47dc657099923e6232874691ef045ca3148f580ce03dc06e48f1895215fc2bb48e98302511a473c0171bf917fe2ff843291c70aec18f45ffa53a17fa46ec1830e55236e0478fa691ab0b34a0048d18b0613fa464c33d01f20a62463c36b25d2015c0a048c197da360a45cc61106663d3245bd06f1d0922d668483b1195d22be60d8ce5075e31c2456cc6d1a520ebc66f48ab915630641dd8c8491570edc1d88c008eef306c1db87769147228c5818b1507762cca451cb0116260ebc59348a190ea2914508489f8c7a0a6243ac8751405225e6048c78911f278c532812915e922367c89028813b03ac04e475f87d234c2319c6330ebd220e02c81469103027c170487790ee17242e58f9a90ef3cec2e38f308863162c28e400d801a10c243ac9fb13f921b622d87dc90d70ec41db8bfe90c303e49264851876e51ca41ecc4f19720ebc6894821997a315c1d78d188fbf1e9c1d181428eef0ec460145b58a8e361a2bcd35f2aa902ee06980cb052a02ec14b457588363b82002c0050aea3b841d3841b82723b320d0c94d0681001604c8095034204841618e9911da22ac00294c712b506860d08093012a106a2bac1a10039121694592d724d100760498095003a106e0eb8ee0872b024c04b8820813f0054013809e83430684161c95d0a7e251213bc0d30729068677185830111007600e80930052009400a8027028252640a2409f866609a2002c00512ed022636080d51141001600280d50052009400a802701123cdc28384528113022400280d500521a9404f844b1dae068428586bf04931b3499241a1813e035401480050896022404c80951d322afa0abc093012e1b2c36682e08177095c1a0409f9dae00140448441013e026404980d5004a144c0b080cb04421a94069801d0052005404b8027012a52640a086bf0aee1b2c36686e10a6e1904974836d06e6068434185df050e3d340ab80bb108221dc775886a8177034c1e38093012a3aa474080bb04ed06864c3894881773a4c2da88e8813f144c04480cb0126009400a8095044205140eb924f10e9022600280d5005225dc281850d089500fe199865c800b022405d809f007e00144bb80d501a6026404a94eb24f62fdc3718643129502ee04f808901a6009c142894d078602ec47488fb121216d469740bb8112253404f803f00de068449480bb123d068604f8089007e01bc1e6824912ee02ee06983c3004e0a1406a80cb0132025c04a8295052e3a4c12b857506821b8435f86a7131215e432291f7017647d429681a1111909260698089079a0f0c04f8027050a00fc03788db075e0a54161825711220a7c4d9409f811200fc002806f01aa034c04c80950b8a092420d86a5013e1afc14083c90d961b3437186e11cfe1214ac08641266214dc12b82870d0213fc3bb88ff1396248c44a893b138d1dde3bb88e911e2242447b89011102154c91b477781a60f2474982c3053e055a161c093012e1dda124c5c5011200fc0378093012e241416188e304921d6c605884b11363d8449483af13920a7c3bbd095006a038404c8097243a155c90d475b8cf21a0c2ee4249807e01bc04482c311c624142e2835f01a6026404980970eee0ae44688257128e24a41e182d9135e) (ReplayFast.packedGroup 6 0x2a62842c6190c95181693a926f0c0a487a828c02d003e3304390800a9c9f50f416d4d639ac638ec8e48e4ea01b42a40dd91a69f0b1b2436883e49c0b0aec8424c578d2a315a4fbc08f0116024484b47b99c0a27da207c7bd0f72103a7b9cf73228612648a24f73893a125c8a34e478d821a1c271c4e31c8d39361068a029c8f13840184dcd8a8e362a67fc22905de0aa2651d29320a1087e10f902680f301e4888803720ad21ee1d2887a981308cc990838a823f138c08f46f5a2e21bd49994add83ce07c488c472da4be1cb48f74a9f8a8e363a54ec03701ce05c403a4a9181fe1332543ce471c9929f607380e120fd29d67b9956d29a50996309826504a63bea537c6790d06177a536c23d282916c62f685930b61278636686d3066619741d486d304b6278486e49db90a232722bec3b113b5064e0c9857d07522afa503c543156527ce12d833326ba19744f0c2530b0e40324edc3d3283e4caa4ebc9d71595099613285ba93b328d4565812917ad26f6012813e91072a5c2a0854719fd21a667a85f91a3509963a482650b85064e28281928f132684184908c8f03093412c8030863703ac18d87810409176e6da8882886f10dc8c489f2886f04a45cc41938afa0ea41d285030bb621a40c98a7515922774ab286910d7220743c3872f231645dc29189bc832721a42ed8503074a15f41d4819313ea07ec3c48bd48327064c0fd8129086e55920c9c9d914ee46248c581931451276651994c3140d21a62be886913af15046e748e78a823732434c3a90afa219e96d8abc8bb7140c1d08d1307420e941d48867152d15f61d483a5074246f42ed857d10d22a7c54e8a8714de276c1a38eeb262521a66898867941a2e9c63f917d1a2115f6282857c8bb715f42828ffb031e15ec1d4851f09ca0e9447385db10ce21a44fa8a3523164622434c1291521219e4eb88672312462c56545db91ce15f42828501074a0ea47fd822f031e15ec28f84e50bb6275c4ec886794fa29b4434886725ca0ec48bb9077104e334425081f903fa1ecc2b082ed285927661d283a90afa3fec0c7850511ce08bc28085db1596462c54649d793c2275c8c589d88bb73fec0c785db13ea28d48c58a068bb7176c548cbd703f61e2683b8b988bb707ec2b484db0a8e363c97290770f124c4c4138bf906861ecc35788fd07a62df41d685da91cf0ea48de857d0a0a0e942808ffb045e15a40af83a109b637e447384ab11f929de5198ac902522f52473c143078a302451990ef045e44c48c1816d034a239c813457d95ba46fc2be83a107522a522bec57d07520e94539457d875215f42a28a768afb136c2be85350a9645dc1d48a9119452a2e65a85ef196129de2a18f85151515f61d491bd15620ea41d283a1031e2b74ab48a950afa462c53b51bfa37a0ea45584add87522b725dec3af07312eee5dd8bbca37b140c1d49250a33b4a3c7354bdfa1c6400488c4a7997be151453c518ba3862aaa2edc6d10d8e176c1c95189951a04a45035183a1de467c0b5913085e30bd417891d8a2fb1a446ff462185ce18828bdc1af28f545e612d935ca2ef0ec441748ad834a3fea455c8ab11592aae1d894bc82cf2aac5704117822e059a8b7c6830cf219fc3428237287a49e42ef4c578d2e1a4462b441983c210620f2c0fd03c945ae0ff907682ab097c0aa471f83c21c7a8b3c69b25314596072950aa2c30e8c9855153811e5492897c60f287d413e0f6904e994f00ac65350ad8d0242b27b9c4971ee54256232909499cb19b4672449f81fe127a4fdc6ab13f5196e0c4865a924f03fc4935127aa7a552a88bc0e12a051da619a8768a22300d494150e98d56538286dc1af29a11a7e359869ea13f184484f4cbd88e232f286cc6730cf618ec2f184b30d8236c4a8a80b4a1a70e9ca2c50b986b65192858c637090d329e00b8ca6a15b13849bc455781d2155a547c017151d3c2e3608f0a8d3f1a4434f509f8742520a84cc61323f542562528fee913f227c14b441981c6106268fc2bd2a211cde1d4931c860f0c1c39b444b88ca36c41fd844b1ff6230a052c0e51a3e029213ac2f704e91d7e22b875ea11b19dc8584ce58cea1a0c33d8ce4a10f0fcc9b15077a8f6507c972506f8c2e4c2282dc3af2071414e1d18339041e0f927f9cff328853b663458ed8a0930ea420f4e8d87463a32820c283047540e61a58b48a04b14440b04e599cb21ada811c4b50c81408609093c4a03f3c74a55501b8c3e1a647f84f5d8d163d7280bd4751f7d40561858296a02307ec946941f28f5395630983a1065e47724cac3a10dd22652729c2431e1d392e90c90ab057a48ba723ce471c96189c7274e478c36187c7234e4d9c9a395430c8e5285430a8481348fba35244f40b79032893f12a447d4275893e173413a500f8b4e0ada806d27905b1402628c8ff7897a146a7f9c4a907424a443ac80fd13891e9e37587a69fe32024325480d8c3e20327f7c58b10313fae07d82209fd3187c87694db0ba13f8602c8db502893f6e8c9912102de402a7ecc28f1fab0c241424fb582a244c27d7c22303193e6e1a993988427084c79a4b01875a2c027c8c34b102d204e12184bf0f0e204c2d9457d87624b9441788270afa3e427c2c3b11f0a20ba7c8c7b328f53e162a5857d17da063ca604f8384863b1e76392e49ee324ec2ef4f61865a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151469e49ad954e150c55049a99512151c647433186460cc406e49a7819e0c2c04382929307151c69f4979a5fa44224b9d0971925257e677854319ed255e5db85431765254614a89370521250614a8291009e24de07b808681df381c077414d829a326a49ac30120291cc639880ed03bd123619c848c81e303c405b40138026391a271c01309c51ee600987b88f03004c3c04265802609920f2c01303c924ce0098ff28aab004c2aa492f802631e2131c01304c51e7e009879e9213004c83948f780264f6a470c0131d45237e0098d6c91b3004c7b048d780264dda469c0131211232e00989c4918b004c610474980261d22246c013091922ee0098c86914f004c52448998026547243ec0131e0121c600992f890c7004c60d485f802634da104c0130411217600994b290b3004c869485780264aba429c013293121360098f9a908f004ca2a4845802645ca421c01327a920fe00990748fbf004c77d47c3802638523dec0131ec5108e00984228e43004c390432180260c82196c01306590956009825481bb004c06e44b7802612da018c0130061152655185471a7110d646185e0801f07ec094800e878708f47614377853e1822162d103219109d600989090ab506fe1a58bbd075e3a9479f83d3021206cc0ce80c30a9105ce5fb8b0482ab2fdc5fa414d992a17d464c413f8e0e54bc32640d9985a17d4617403f8c2200fa06bc5470a8234ea066cd390a7e3512058c6d30fbd01b6009813d28ad01ae14193ec80d34c148b64067821a0582011c8f702c1008633c86be803f17a4777401380260ddc49740138046004c010841d00260f0c00f8069028a01ac033825f052901a60b980b1074624d419780cd00264ca40b980b104222502010c06d00d601a40df883f027e210c0109135224244ec2e5814d298a24d40b9833b01b2035c320414d926a21344dd402180da24bc0338935037e04fc0b9815508aa0cec06c80d700d6053481890292056402c2e583e90042211413a94170c8640ca010c06700d6402c036902b125e115449a8173065e035c0108151086a1f0c9938a69056240620a6c067126a04fc0b980b1067601ac034814d058a3f6a0a6c13f02e606fc0aa8935107e210c0b78847108a05340a880b106761ef43b0932c8f7b24d409f892f08aa05cc19780d700420f5c4658f4b234e00ec1f485cb086a1ef47c982b12331211e49a817300d601a41c49417075a0f5c4bc884d234d211649a817306760c4447088d711be17d4859484382e602c41d18935065e0f3406b806b00d2019c0108373223646e480282b102de46ec8c683d70386471c79d83e322b504fe0b981bf126a0cec1e1831110be21744b9813f0d2e38b209fc3c3027d20fe0358067047a0a520dfc0130786007c0a280b1126a05cc19d806b00ce0a5411e81bf12ae0b16108932c837f0f0c42f884523a604fe41f8846816302c443888c512bd02c6009801f078606fc09f80b11266255a058c0b1078606fc162883fa94605cc035806907120eb449a833b078601b449c8862858b214c34a82c5108d1cfe2fa93ee858b21141a288a725dd02c6009801f078606fc09f80cd126a05cc19780b110be226443e88bb0252254482b41bf926a05cc19d83c300da01ac0348937123e20b43bd8f7f037e217c4e6898311c226b44ab81510e7e0f5c8be9140837f24d40b9839f126e0dcc035806d0ef63dfc08d823d105a247c469884d037e0f5c920917d11ae2b9446c41bf926a05cc19783c30622255c41f884310ae21642c982c522b206fc8714979926a05cc19d89cd135a274c37c89ba92e70f0c49a81730676217403580670bea0a5412f885692a3028c4a849378786007c0098140909b097c0b9833b12e624dc42689738bd617d44db4969873e24f6375821507bd24de0b9833b04be26a249ac06b00ce0a5a499c0cd0ac5156e37583a30ab5243e1a3852a90c7217c42e886322d22162485c14f03e63a92483c18f1779240e30c9382919b17bc46648ef8ad22df2472c3af197e49a2466c6930c323962426c5ef134d1cfe2fa85e913751c761d48613234102f605e807682e705cc42683c39282143c49741ff83ce080a0b9c17302d201a4033801f002605149c6897e82e7243c06b806b00d2019c0b98fdb1e9607fc4bc83c3119a0f2438e43c380d601a41c49417075a242c4b441ff83fe25ca0b9c1ff12e60f0c09081f5121e1cfc47286970d722094384817302a20e0447748e5819a05a411088c58a0224ba39fc1f5121e01ac034873f11990f0e0668169043208840fa892f03fe243c06b8cc10a020f0c4818907118a41dc4724907921e07fc06b83c31206019c483821f02a20edc410490780d23a2489883b7120d240e0348983120623844e983b11f691cfe1c48f49075a1a3c39f490b8b9a3342465c06900ce223238ec3b705410dde286894083ff3d4c48780d7019a01ac034806707921c74286850712be242ca588513297608840ff8fdb05420ddc889471d81ae0f244878f8b126e01b403588cb127a24cc1db871d126a45da49bc06d00d626fc7c588cb127a24dc1db86e122ee1afc35289359a5e24d24dfc647137e3e2c46589350bd245da4dfc0d901ae01b403586a5137d45f61d6917780d601a4a985171853622e28a3c059270d234e34a869711a5425e2a18c8ea11b33247d7411d823a) (ReplayFast.packedGroup 6 0xf4c0418909078253b406e49cd809a0a0435693cf010a2b6c2a9826889d30d4c2744983976a17e45e6496f977e17e45f149498c2e2522450cd150bf233ca412cd530bf237923ebc23d283516b667d85f91a51154e015835928f113a61c5946128664fda157d4bf05021ab40a6800502b20f4c15783c1067620a4041807f01ba2424a7642af855e134e359851487a70a0435680050716417453784b30c7203742aa808310510d9614086ad02b200141b242af855e05321c3c28110520a54188823d185d0abe0428a4b10520cf41e386ad000a417421f80dc829b053450c85f9055e17d42808d4e855f28642fa81679bae150c6c5414d829a28642fa9538829b0e1c0b3814d05021ab450c85f517a60d4c4e1838b071e53f40b0802b021a0abc65a8a0516ae0a7c6f7438782ce05340d682810d5a154c50c85f90d6605641c38bb90a1e2aa456f80d6870f0a043568159000a143c5dd83658d1a0d4c581838b12120e1a0b3c14d143217d47048167025217d49788cb482cf059c50c85f5146105de26986ad1a5e156434184e882cf059c2a9814d035a0a043568a190bea17e40ac8bb90a1e2aa456f89cc82cf28643eb8a190aa605342fc85f502ce3824687928d14622094413812903f61c243d98365232e0f4c0bb824704860bac7aa41678a1e260a0a6c2810d5a154c50c85f50d6600142d6814d1142059c53d93cf15b522860028c7919de2eea0a6c5ad143217d42a98ac7143217d42fc86b3000a33bc2ad89d3029a0cbc7c18b3c8b5b28642d687d78bea36fa2d6ca190bea1f5c2d68c2d02cd16b62d68a1918f217d45e945ad943217d468785f50b5a32d483b8df68b5b17d44b8896f146237dc65a81f9251a209c3d9881b251e20743c3869525e250547ba83b1285a16b409581250482157436d88a109aa1bda3ebc5530a1e28642fc954c8b5b50542d6948e8aa728642f585f50aa630c471345539432323c2fa855289d31a4435689390bbe108430b84e90fae3e022a9c2811b7e154c6eb4c8f943217d46fb4a199bc217ecaa68a19190f1404aa04adfa15a559a554c74722aa178250ccde10bde28646478aa915bd2ee61e083290aa12aa635985471b4d28666dc8695190e1ab42fd8c8f0d6600141408cf519f2274c554814d143237fc5dc835315b634dc6978d569a6f1b04856949e99f300143568281279e2b6c5608bcd0d2a28ac6ff8cae99eb17ecaa0850f2a99321e2fd86b319ea274c2fd8c8719f1237e356828102b21a3458188de990f17ec6434d2f8ab2134c1c5838f075a052c2754cf78d02177a276c6ad09a21a043428939072610840a584ec997f1ab465f4cf5aa82143c616cc1b185932fe17f83011ee105661ad8158991f323c359891d2a82378400285ef1c6e33bc2f78d2119264242647cde1050217ecaa086b3000a32fc1d186eb04220f7c1f283ad07820ce406e8cef13a635546478d570ab220ba677c3a304221bac64a83de997f34246f28c93195d32561e084b699270ec43244c8fa15a15ae2b58533090647ca643c6490762325208fc1a3023d31e635690cd074e0d4c0028cc120a2002c1408721071e43a40b04c598a8636a22a9c6ad0aa61c344178617075a3dc2618c6b30a86369a617ce6307a130b614083890d5a509c82e844102c1309e1d88cd08c934b9441387b319a219241e84c219212004a60dc3c728660c344148469230d2b6e1a9891f15b604341c745d78d5a177c60d8938870f394449c83870bad306e21f8640976f42e4a3c4bb385024d6a5cac279049e0a52581c25d16052df66af85fb1c412b962a9870c95b7210ca6c4aa7a2aa4e52187c27f061d2a963cf8ada95431a442ad83111c59292626e88f693b7085c79a495da5b22f42496c16b2631242e0668d5090230e7c9484551842a0c0a066c549019a4d3a0fec47302bd03360fe83d5019914ae10681df1f463c720fecc250d2e21446a98c9103fa14ac67b8c590d7218342a58551103a33cc67a879b1e262fb2295c1ad0a56351a2b0c29b0c220ea4914452ba2d614aa0fecc91019a0f144288c251aa635240fe8bb51ece3da47d1927d166d14ae1a5928b18b253a483b8ea5103a209c250879b0f6645445ca942d05ce20420fec95d19e215ec498892d1a9a28542ca894f06961a5c9458c5929d241dc485881d094218b40fe852b0ac125761d3820d027207640c7895c91b705442ac81aa902303ac4084801853e39ca312d393057639ca291c6eb04220f82066cd51019a15221ccc6eb1db5033664880cd035a354c6a48c251a9e55345da83bb265620048ab8da122fe3b2c7d2881d03da148c12081050c4a186c3cd847a81b31fd49a040cd9aa2152464880cd13a603641cc891c87030eec1a5869129d24a2c1c0881d1036209c62c81e70f361e3c3d984a122a20deca1680eb11b5033664880cd1aa64cac40e881b0f364a3c61283bb280a4b840c7854b17da14d46a18685129e305450a413f8c3604fa1ccc1ad0d3a0eec1a585c50d723a9462c881d10361e6c3c78399072e0dec0848a690ec64d3482740d981b2309a4e9cd691afa35ea428c85113a6303201cc0391fcd274e4288e1d18f521464ed83af10a230c211bc23705690dde1d78376938b15145db40d781ae27124e6c5411ab52716552853f154126fe2c880129377008c1c449b7853e166a4d6c9ad0a8e)) (q (ReplayFast.packedGroup 6 0x3a943b38b2f236616b216ec5f90bf6378404192e5103a1e6c16e8bd1171e2be44a583d285bb020c62283450dd20cec34892ef1e22148c1f0881909460b746c14ba981061acc48584e50bf205a42e2808325ca207440d87870f361e3c5dc8b9d1156334441789e70ece2ea41e94767a3a64d041a291d11e723a943b381f1257e52124f3cc0118322e3c4f38b0a977317ec2fc80830d66358c6348b731296336a5d4c38117512e760029291067611e45a3c8a706052b9631b84490bc129ee0c383de93c7338c2f98c9893770ea47ae49a78446077a47ec0d106811f5e59b85f316a51c369dd8b468aa70c0414b44e98222050226fc59f1e860fcc706435f831e54ca0adc5471b5d020e2a9835f09be056c041870d0bde17ec274835329ae097c13994e51a162a2c5618ded202236ea274cbcf09d22ed2386c35f02b6020c5e9835304be5394a7189a68aa70d7c0ad808313761c342f78bcf0aa628b2386cbd31462154e581800504be1e8c4f181330e910d7e2a9835f0bde137c0ad870d0d3e1ae440d928f1bce37b46dd861b17d22b941d68dd3151617bc6ff8c9315861d84685460b853e54cc78c860a8e1b154c0b484df02b6020c35984e90a35154e1af85ef0aa637b46f3861b09be17bc51685fb1a9636ec572850f1ba5154e2fd815b010600143568281261213a47a1819f142a12cc06e9515060229ea274d3090d5a0a047a184b32a2a0014667838a86bf056c274863b11fa0d7c26f8df71bde44ac6df8ae51bae334438683ad0a96154c68783b11969154e0b487610286270487a44e991fa05a426f815b01061a2c00286ad0b3e0a049848f4321b212cc32085530686333c2748dbf0fae4a3247ec15b137623f46f48a310be6143c6a74b3d8da6218a56fc6eb253526ee26f815b01061a2c00286ad0b3e0a049848f4321b2067c25980dd2a2a0c044dd8a7b85020e240c1882894470eb43b049a78c762f4c6fb8def22560d4c4e18b57181232d414f921892930cbc2ad44df934e17ec2f789490106056c26f85011a95269e4a4808302b6137c6f486930d72207440d87fd251e37dc6f7925b0db211cc290815f1b9525260ad808309be23f42f792ba91fb056c0b344df8d5e1a2c002859f05024c245d98f4321d2436422484df11fa0944274864084a30984128803089d30c049b284e9134d23f635782811e861124984951528891efe2a595008ebb044ca5245b5819e036c26545538d5a5454011953482b7154c25e815a889b0e9c3fd43658a82151c6cb41c78a9217cc2da415b8106154c80b860f038e098437383650cba056c25d8ced0c8a09f42268db5071205840c18296889b24ec2dd415b8976130c002844d02b6021c52580dc86cb12ec0028554838f020c2a990170dce183c2e181c7009e0d9432e8293097652e21b2c32b067a154c0028364889b183c25d87bf0afe23f422692a50eb9154e04185530c1e0014431802d24a221366538d828aa7020c35980c7135a154c04186b3018e17cc4a48dd284ab09542d0884c9433547c55f4a079de600144cad44303ca26522a9c6b30aa61452502c3331f4618441d486c1278245d24f3d2e5104e1ecc40e879b07623b1ca4d942c93bf47fc84e90a292df49c4560414d93be288c05189e6810705344b784bd010527362da8ac28107273404185f31a91020e0418ddd139b17e404185eb1a9525be4b78dd112de020c2f58dd292df4e9c04185eb2a8925262a28a069267005c9b8490f9af24dc488448a1805e0ac2434c6e913621972196c6e90c2e18dc31c8cd1065a03741d691608fa70e1c1c744ed80aa077a157c4b9055d11e63699494870f0d4c0b0810d06d90d9625d80dc82ef2424035803081071ab40a68005050205dc874808306ca0cec56d8933052220a4026884504d20e2c1c785a726d60f0427d8bb308920374ab192ab1f0a11e21b2c177029a0d941c384ed13050e1e041838689db13b41b285ad99e217e468444ed89da1f4c2d6817706ca4b9440e82810bc21a442248b390b2243a443483ad105e121c0af88a10bf232444878d44914332bc4878dc490d30a0453785e109ee54d22d6c1770502178422490e9090e16b23e9c14d09da05dc1b2828121d2185c3e98cd1076222d42fc8c908fa742c42d6c15f2595154e041952889f71a0427d893889db05340bb808306ca54a2274c05b26a50d960a68177050227f44e68639029a0014157c4c101b9020e1409289288a020c50c4177829a154c502817706ca0e1c15793dd17510abe0a6855302ee28141b2838712de0abc3e9861719a20ec41e9cb970bf22e721c3c2810d5a13a21b2c14d055e28143e9814d02ee28142a9836512de25241e94177829a154c50283870b5a0abc140817715be13b430b87d3897629ea276d2e510361f4c94788a10d221ab466892f7075a21a427685330a6a1d1ca7e942495bf0a042a5870d0c2e17842588a7a82ef05342a98a05070e22842d6828102ee21a48568adf0bc229ec3a384b10a652b7e31c83c707a50e1e502838715531acc28d4a7b85021ab49818a6f0bbe17843368ea8870f05342a982810d5a0f4c1d6838703060e3c50cca6f0c720f1a502c14d097a0aba4e9d55913b9273631b843f0bc1154e14086ad000a0cec49991fd105201344e680830aa6558c99b826881070cec41491fd009a0a04356800502b2) (q (ReplayFast.packedGroup 6 0x4b9440e881b0f364a3c18786d719a220bc30b854b0a56236236bcddb15861b5c57393df10d6305a187c08315f20f1409d80050d5611049b584b9055e0ad42aa8639061d2dce26d94131b312be64f1813b01060e8c4f948d98bc212ac46c4ae79dce17ca565c3a704e60dcc09e88469587320ca20916710d52a7e1d3806d108e0db2503c0050a5617824f9c33b25220f2c31c827f29cd2366299867719ed083e06780d1041e0f2c46c49e38276278625e9250938f2a7c56547d7819e086a2f9cb2918fe252c686452b84fe0aba1afcc330a8e2a0a0adc6ab138d04ee09d815b15f204ec0ad85fb0be637a20e3c62729d1056e0e3815b06bd071e2a4815b82b600140e3852b0c1e097c42c92f50d06099a295c13b13cd0f8634a869718a5071e2f9813b038e2b0a16ec6110666278486e825b0b0e0b8a0adc13b05ba2be416e815b06bf1acc06383e082b70b740ad835f0dce0f8430889f286bf26b416ec13b0bf617cc6f4815b0276020c4f389e10666096c84c87290521056e0ad813b15f20b7404186b302b6031c06642dd8a92056e0ad85f302762f3a0adc5f30bf6281c09d815b0fae1a5c16e89e316f639144c18d2d04220e8c1af42dd8fae1acc16e80c70be617e429547d78be604ec5b9415b8be617ec09d87d702b62b9a3ebc13b173a17cc2fc87d71bb92e762f98b738106311a503ca07269d2be66a585ef1a9d281e09d8a0713ce17cc2fd813b1bd229e635980c6940f17cc09d8a790276279c2f985fb0106311c6f487d7940e04ec6f38d0b0fae260c6584a07a3a608f489749e78be617e46ee435fa5e21ae4090881d03b21e6c1af48b384be4f62412c1df211a07623b3cb2d1a46252c64242dd86761a5c35c881b0f1e148c1d6934104d6474c707823d02420a4c1118c7c827704ec49582dd010622cc6128d4d166e353c3b38cf1062e0ee46484767827622cc2cf8767272e097c2f28db526aa1acc416805910ae279c412934e93cf22cc2a447679166020c6128bb529de22cc59b8bb5010630941a286971a9a04ec9b285e50d961b4c3b38cf1130632423b3cbb5269e15243b383f51a721acc977853f0242281c6a248b382760b742fd859f13ce4e5c12f85e50106312c6f78b5711662dcc57c8d0e96e736d49aa825f0d6620b409e8857104a059a4f3c2dd0bf6020c6258def13ce343c597cb5715f3260c65a49e785ba17ec5e9808318961a5c09d89e715f208f45d84af997a6312c1a2869726ca179436581670ece0fd46c583a30d664bbc29f81211b96281e63e815f0082084c28d49e785ba22ce2fd88b19b9a2b1a412c21127b2156c169851b2a46057c97e4767882e3e7c02a8c7c8c1b1e143c792ce8b5b310c2a28a8285bb04ec7df808326be4c5412f823d05ba370c8e992b685bb4d7c3078d011f7e016c3598005018e138c7df8db52acd04ee04186b30276242c2fc88b082771d9c16e86110276020c5038c45104a36e42d68333076e53a43068617165e374216ec76705ba2dcc2e2852b9752279a18fc68d182a0e9c09c93d90cfe14aa16ec2dd010630bc16e80831772204216ec76705ba020c18f88b313cf34a471e8b7719be260e14f84849167020c16e8767063e17145d4431f93ce31b216ec767173a0eb44c18af9104904ee18f82dd032604ec45982570ece35a42fd8e410c222eea459c0830d66242c3b3831f05ba020c2fd88b318d2095c945881b0f1e020c63486910b8a336c1a583bb19a20dec30b826b14de36ac1c08d2497770ccc45c82e316fb03b4a1e829282770c7c16e819301061acc09d832d019a17e42fd8e408277020c359813b12152cbe373865c82770b740c9831f0ece1a342e28083000a17ec4598c6904ae0dcc66d836b027645bc423838121d2349413f83cb29f122ce16e8193063e0cb63468257117245bc1b5431f904a0c7c16e80830d661d9c196890b116317ec6f0432d96e64b9440e878710361e3c3488a2b179a30e4560832d0b5a4b643fb816b23650cb6002832d28850c7e412816905ba0ae427280830d661d9c5978b7325ca207440d88270f0e4a3c3c787b31162242c2fd831f1a4922c63b382dd16e64b9441387b310361e3c947881d0f0e05a415c84e50c8e2df418fcee729d212848d993eb03ce03ac176831f0efe34d45dd88b311624c5a5ddd2d9290a1fda5bec2dd0ece2cbc6844b7381063112597c19301061acc1978a070732242c5be85fb18b10b7604182dd165e2dcc3b38d690bf639045bb8e3d18da1acc66f829f177610c499b4b73965e0b743b385c501062dcc5f18c2f90220cec616c3cb1813033c13f93f697c7020c5d48c4496e7020c35980cd0bf6358c6348b7319b64a2c96b894a965f0b7404186b3019a17e42fd8b2f18da38f45bb8cdf1c820a7c5dc8b9d177712146944b2f81061acc16e80cd0bf617e42e28b2f1bc22ee61e2839f266e554c5c7c3cb01b62062597cb2f171e2ea604186b3019a17e465783810b592e3e04186b3019a17e46224b2f81061acc06685fb0bf220446f042dd904a0b7404186b3171e2cbc4854b8f81060f12597c9830ece0eb457c91c317712be6041833b188a474c972823d10364d0c148476781061acc2fc80cc85bb020c35982dd12150f8604183d38d66033216ecba90b8a17e416e898301061394622834525ca206c3c7881d0f0e020c4558cd1105e) (ReplayFast.packedGroup 6 0x4cac41387b30e6a1ae46028a0f161d1cd605688e12656207439a896291c3313c05686970d6a207441387350f662e044c48d328d731ae4583411f8b3a1312077c6c1074e4c9434686870b4a23841b880ef023e210a3b3c3810ecd2a2e8669250928f097402c8372900331042a08a828baf2aa42cec59d0d5a0a049e78667100202148668b0302b22e544148031197e175c34080992ace0b0a400c3530d5a0a041c5838f070e0e7c60d466786a61ab4140838b279e27f4a8a830d01aa2b6c1e3459d8b3a199c4a687a70a562004a5f808502720892400c43b0b4a00b4355850923c6137499884b51b31199e2ce83a70d1a02b43598667010a0aac28786ed2739199e0568667128e20044518b0f21f62c4a400c0ad18ae1ad441387b3100231d46028a0f983a253e18b942c9003315c35a881d0ffa253c6118bf3100230624a7cc570e79251e62b80ad128e228c35a881b0f1e283c87d8b611646253c4f54a0f96662c9c4f8905b16c5251e62b80ad128e1ad441387b3131232245078d17129e34ca4c4c31707a24faca3849639be632cc1c08d0c928f315c05686b5103a1cd63cd87348e7b1ad4411870724e51cd6417826317951c361d890fa8d7330449b78c4e8ccf167428086ab08824dac15a83c5015a1acc37686b91b4a4b7c333921f076e0eec3248c888d730e9c34686c12739199e3868ad9053e3282324c6970d6a182e41185ad8e0e4d5a2cec0ad05ea49447bc93f088c7164434193c90b650c3e05692bc85eb02b41af8bbb246250344e3427b8b5a2afc54a95690d2e147c1d7834b0d6e1cf440e881b0f361e3c9348bbd061e517211dc27b05ea08ea08ec21118fa043c88441118d8a1a1c088811c85eb1cd415984630bc1098613f813ba0463662056cc070bde02b40418c47180e02b4130813b05ea020c2ce8501125630fc6248b8b18662c1c946853f103a206c620879b0ffa4a3c627861b2622152c3058bf88b3b020c0568c070bde311c00280830276301c05682612a5630040ad930118ae313c35c88230e0e31245838c110c360c5c32742f5810602b436b42618106301c2fa8c45015b098460385f5015a5502112c3a30416251a056c13b0a1e02b41308697180e17bc2fa813b0d72206c4b28bcd1456258c6ef834523a63e540218125044a14046dc42258f1e05445a4837f044a0bd431187630de6167426a8666832308240c840ad815a098460385f52a8102b609d850f180e098432486970bea001409d80ad0f4e1ae440d878f1a1228ac2808db920b632ba324c0ad04c21a4a131c61b29d10986324813b1312098c508892b24a2098434b86b91f2a474c40e8121047a1e6c2f286d31532063c5458aa5a6ea3752545ca8b0a862d0ca998c9e95172d3ca998cac8c9304ec4c4892b000a2cf412f8c011b5619240adcc0104be179436983710d8a09842cf868b02b609ec5524989980e17bc95d82638276143c131482f9be632e46898fad16b5098e131813b105e474c11e846b26c9098e09d82630a022f1c4fa8bd7129e2e62417c13b0a1e098c60385ef02762f3c6f38501145a0d144b5869723a63e5435c8043103a206c3c780611b7604940a88b4906fe089417a86230ec61bcc2ce84d5102d098e4c4813b04be001460083a706e204d4133892f0fbe098c9808b3d151609ec0ad86498d2e301c04186b9103a206c3cd878f179620bc1db86489517301c056813b0a021a5c35c881b0f1e17bc6dd8d0b145a416c5454989800a04ec600930104be2cf460385ef139a09842f286d306e205049188113021e4cd4ab28381138d098e12989890fbe098a603cc170276143c6034c399bde37dc5ab894b19692cf612f8c0106de0dac0998b3c986316949ca4c2f8ad22dca3d3c3a70422156c295832f067200b400d861526e21e9c97f81da980f02b46038166982f02b40b34c07827614040568083189628c46df8df7129e32d2600c68306aa0d5c3ef9396859b0b346524be3873e1a3412b832f181645bc16d4bcb8be6344a130c261173d219e43385470a8236025ddcac50a8e36225d8c3a1065e0e625d4c61b1c6d2e7633b868126612b9e1a28c068d2725bc2fa88b0861f29a41be81e903660424a898762815b04ec34980ad061e020c4f1c33304ae22e439484710525261e22088ba8d2702b418789e3075204ec25cc6110666095c45c8b7b287a119c2f094cf0caa261a056c30f13c60ea4308808306661a4c25c80cf015a0b8c16f824d056d1a4e19986111256096c50344b9861e020c09d861113c60ea419984b9140e08f425e8a1101062b9c5ce878d104e1ae434b869318cd2e76a0a92631801281e148872905b512e609d84b9173a110400280dd0c72281a5cec13b097a12e400280dd0aee18e413f88d91b052d962338b6496f7393c14948af80320934a1547778eee22ba57cccaf188a377c5a88fad1a110f8634983e0861f04ec25e830f13c6183c09d800510c62136016884c861f04ec25e830e95cf17ac95d4ac388e221a20c8c085027214240c8430f861e4aec2f5954090d30cec14c82970c7a0c2c18488688237046c0a4836c8e9b183c345874c94234df45e5486b903a206c3cd878f105f313c41e882f16b637cc7d68cb8905f308c68c8c8d20722842187c13b097a0c3a36bd3df188514ae565825d049e2a7a187c08315f204ec0028ddb1b06)))) (q (q (ReplayFast.packedGroup 6 0x464ac89550d2e165495e82410ea20fb40088d7f0a7e13623b3c731015a16740b2913b02a228c41318a348e6b183c95447318e623042133c26710b11cc668180ad02ca44ec0a88a0c889b208c383908485eb1a3422642e385ea2dc216dc2db05c61ca4a7b45d18b321bd430c88cd0536174418882d904d653da351c3a720a119f60708d1e81631b1c058406b8b4e01aa333c6e50c69065607e8194870700b465341178706045a324d3c3002e4cfc36386c10092012ca26410b821653d2138c2b92445018e03182708c4b017c70940e581ca263a2bac6270fdd081e07382068ab31a8c3ea444b894a112a29bc3111d7102c636680b089730244a6a44619e0e2f021b8c3331d8608f4196c47105310bd64728cd8858715ec11e85e50da61cc4161919b05310b0e0d681f503be07640768e07206200e489d42b78d662aa428c84bd02b50336a79816306ae1dea000c001019a0e9419640cd80020334ab782b71762494215bc00113860334ab7815a847749ac81d845924c907be17182e106460ada0d0c15f095630ba066c00104ae0e9434680cd17c621ec6d5832f0d9645bc44381ef07c9033606680011386095c60586850cf20d5c11d82c30342110409d875a8343000412b82c3019a302c34280ef03410b0e13f827b86460a420d0c9c3181608ec341868502b614ac21d875b22aa0684202423b874a12e211bd2790bc106860cf86170d0619e41a18685015a315c35b881b0f1e11847bf933104d626e425a853325960cdc838929528824b3c1d8855917f904fe995813f10450336000892b13860e9412b80f510f62aa460583550d0610540d080ad078a105435980cd24964904455815b081604f44a28a9e8443102c50f41a1a1d2111c4fd827f154d03d6308833316f603b417140018002167c12f93970bca1b4c07a94e306e606847cf83f31e8609fc6b3935f0f910686a72825f0bca1b4ca2d935f1ac2300406580d3034103d6000825f0bca1b4ca2d935f0b3e4e5c07a882d26022534a71805918023b144a08d6704fe1f2207ac00104be1794369935f0b3e4e5ca71837300b203d44a0827f1f3e0fcc6b3819f010e0d0414c40f58002097c9af85e50da6516c05680f518ae1adc435815b0442025404b80930132032c06982c30a6e0d042a5892911463e92110c59f272e104412f85e50da630041b8823b00d9056e17a88b081eb097c9af815b26c2034c06a864081df27e41614001815a000407786ad06a60a041c5838f075a088448f83c106764cdc414817901ea4b0c572884913fa185c94a897c844303bc000823706a61ab4140838b05020f1ca198639149630245b2829081df00040778221073e4a444f98bb8844303bc0008221063e0f1405689c7246217cc1af4221800203bc2e280ad0d66088413d83a70aea145460a835727b2210c12e8139074e021421d8a990eb6332431b863904120632110c0ef0b8a142435980cd082a088436b45f3876e4902077c00101de0e7c294d291067627cc61640ef800203bc294859d8d664022294c5c50a021acc06680ad082a08846278c452656207425f8c33015a102c7848c4884430f1405686970d6a20743cd882f044217cc1db838124ca0e1e2058c9e84431d9c65740ef8b8a02b4359827b0a321acc28e80ad08821aac6c18ddb09b62dcc077854b0eb6185c838401d8196088400e431985660a42000c5290632433400088b086331acc29486ad06a60a041c78319073e53641c38a8f0cce231c28e8eaf0f4d0c6629483530d5a0a041c5838f075a000434680ad1ca20c641c38161176e0e9c08685910f4608f470492971a4a29445228ae08633199c18c4529800231dc05686b5103a1e6c61c8c4a87fb2db47158c651c5e252c669411f9a1e312c5978dee800302b408f86ad06a60a041c583ad000243344e390fb177508de1a986ad05020e2c1c782370f4650cc0bd828e846f1ab414083530716246c1a986ad05020e2c72881591606237c421890907fa4bec2f34001823e0d4c356828107160e3c1d6859d0d1a02b42948237073e536458a8387151e08b494a90fb1f4a185c2eb92fd0c4a02644c985210001189658a82810d5a2b6c48484470bcd08de29483530d5a0a041c5838f075a1a340568e510632008ca7e81610d0216442d2810d046e0f1c3d180db047a4cac87d8fa5103a152c25f853520be16cc00085211c210c661a986ad05020e2c728943328c20f1c18c80d309a514a61a986ad05020e3c34680ad0a520e7ca6c8b15070e2a3c96585d78d823a6c26d88f68a530d4c356828107160e3c72883ad0d1a50cca3083c701a60c6411e84d300460e1c2c883a71dbe29546948a4515c5134e1a986ad05020e3c346815d1f62210a18cc7a3249a0a3a08fc59d0b8a047c2948319073e189426943198bae02b418c89631891175e62b80ad11c20e7c35a881d097e175c312c399289e25a22ebc0ad178649446f983c387864f62294c11f0bad0c66995881d0ffa1a4487d861b272622ac45193b30632397c18b829f0cf9047e08f85c5015a1cd4294932b1542207425f87fd0c922a145838c450c4a3b0a324c0ad265620743cd8aa10c9232cc56294050a82063c7fd8dc88a53313c05686970d6a20743cd87fd1bca14a46f949898ab6513c3b0452999722d6c1a5829f0b360e74239852902be373a39ac0ad11c2) (q (ReplayFast.packedGroup 6 0x9043a88547024e15040de810709aa06fc79286f707661dc43e594312766126c2cd412b87c22f341f081b90022143c34b80ad0d6e207425f812a87c300440dc869705b602b435b881d0f0e4b640908169035a011c008869705b602b435b881d0f360f847268907195d0f8634b80ad0d6e20743cd8af8837306e453981b905b602b400881691536493c02341b9aa8206b416d80ad002205a450880478d2e397c95e80470d6e20743fe86ff0b2a206c3c7879b0f0e0d1496c82410ea2018420684d509ae06e21e1c9c514e10dc665789830e890cb606580d306810b6e918826700220b6c34b850f14f233c46878d130c3601a216dc0ad0022099c34b850f1cba149468442b791660042133d4931a0d068634b86b5103a12fc1e140f59dd6283200ec16312fd004600e8c49003a0d7c00880f50002007405693f310461c1c40d928f0342312c6238bf9283a313a0d0cc1f26ae308a008c1a100221acc1338501018d099e00e80f50342099c00080ad160e311c6228bf90d760a7c40e87fd2766189c62742678d1a3e8c3608193878a527207ac01d015a03d40c986b91895064e359801103421404063801d01ea02b423040f5803a004405681930d76208c3f480f504ce096c309892b0ece0b6c1888c4b267217449c98c7084cf0684008801d188a02b435d881d097e140415b83d28343007436b40f58b3a064c62285950d763b7c40e823d097e0dc407a401d803a099c5dd401d815a1a5c13386b5103a0f8400e801110364a3c3cd8aa50ef23fec0d0818f0d562ef46748ce70fb6338200ec26717760fb4196860f00390cb6133832d07da0f846ef8001015a1a5c35a88270f6620743cd84bf16aa379c65988e518790fb619680ad0d2e099c35a88270f6620743cd878717a20d141b08d0d16aa2394659432d87c200440c98611015a1a5c13386b5104e1ecc40e879b065a095c9048cb2865b00440c98333015a1a5c13386b5103a1e1c5e89263047a0cb407a43e184ce3432161c23d1da507f60fe90bc84cf0b0c000826707c2071e4e681c7138d0f8613392308587099c34b80ad0d6a208c38382c307da0f840a190f90be649cc44743e184ce02b41f0862d26be08f49e8929e8c5b099c16180ad028643e473d81c713b10fb613383e10022096c495819307da056a2f9c9c114610b0e05686970d6a20743c38267141a2e9c7678a9684cf0f8434b80ad0be61ad4411870704ce0b0c000862d0e020f842f980ad04ce0b0c000862d0df633ac4c18b828c5b097c1d386970d6a209c3d9881b251e208c383881d0f36184c904862d0a4f098c293462d857233ac77394e9038e46cc9f5862b0c5a079c4b589b512a5149e8428dec8587099c05686970be61ad441387b3103a1e6c3c383e10022149c398811f04c6376c28082c315fe3eb45d142c3a4c64b6411e812105864d92398c0ad0d2e1ad441187070dfa1c061318b5b120637b237ecdf70df7071c6f4452784ce02b434b85f30d6a209c3d988230fd20f84008825b0c2624ac0c9876705b60c4434b93eb1bda17446fb42f59652343c6858d6f18fd099e29380ad0d2e17cc35a88230fd20f8412d892b0ece343c2e88d0a803b097c97a867b0d060bd400e82668be71bec945881d0f3600441f0859d015a0f142f9882e8df700441f0859d0c1e340415a80ad242e31fc14f8b288b3b096c495819307db0ccc3088a0687c30f8400083ed0a4e4a2c40e879b0b3a071c417459d96a63eb46584527815a1a5c35a881d0f362f2a292ccf11e0e33f21f6c3e1000202b41f685250a4e16746ee81c71bc9167694588270f66208c383881d0f3612fc12b83a50d2e4af47838d87130a362c3089209070d149e6a581c71aa514961f0928b10461c1c0008011015a278c28092bb210a059a1f6c6971a12342c35a881d104612fc3838cfd1e0e33c44f190851a1d0f8634b8011015a1ad440e87870f360f841f68af9015a1a5c35a881b0f1e20743fe879b0f0e12fc2728f091d86103457a8fad17311036933810687db34245949267174d0f8605686970d6a20743c3801107c210341f68bcd1a924b647888d850a864b246e881a102be1aac2398de51b3e37721f6c4e50d2e1ad440e84bf1d863c2415c881b0f1e1ff43cd87870256041e02386ff0b2a1a5c1a292d904821d4403083ed020e1bf437d944b0e02149429393fb0b362ef41799430881b321c22a86970d6a206c3c7881d0ffa1e1c25f84e50b2a1bfc7848ec3081a1404508440d808e1a5c1a292d904821d44030810708190f8634b86b5103a12fc6848cfd1e0e33c428085431a0d00461f0801118910f860088dbd00221674056800107c21ad440d878f145e343482d8cb28b3b004462480ad00221aec40e878717a24b64a088d89145e36f429f81511b9244ec1c1816288c32e2c62293ef160d0ade7838c3280231acc008851a825711845da4011802230fc34a82b70e6200442ce8c4b015a04ac62287670e7a2c1a3b3c92b04b60ea498d861304a64e3c50384d985fa0a12095c0ad0d7620743fe92bd1866123c9fd81258c36313a008c767144e1d9c94588230e0e02b40088001024a36fc8428dba824b004439887671952260c2429171169500463b3928b103a1e1c056895b178e498c96c8ecf025608f40928abb002236e40b28d7f227614fc0b68db720620e0c2378081125d) (ReplayFast.packedGroup 6 0x49443bc884b0c42015c1cf83990dd60f943a280cd049e1e7c29386ab09351de6a27839f24a21bac2c583de8c4349440668779129a36ac33c8685073e0dcc37583e50c42200c24dc49b11a11de63bc832907951de6194839f06e636ac9288485129a19e434286eb019a0f7c40188d101ba11243b8466b867619ac4084009816a1c943358287001117563bc818489371a3414c805706ce093c24d85d5052d18861cf86208f7f2a1c92f47a786120f2a3bdc38b050e0c0a3bcd44f1dc51dc66d5829506aa0a123b3c365258a3b8a3a8cfbb20864134823849114e91d164018f450ed91cf6991802d09151c067eb84c48ba32f7c0b8816f2191126e8948a490061045e38089ee819b0e7c08b80cd0936174216dd56305b5033608b80cd0a2a156c14693d90a35045e39e8f5f019a2624066873d0dca045c28b473d819a1454375851b022f082c09c81168e6340047f1470193d627b487d89f08dfb0f2c4d8462d8c5a3bca37dc48301b9049609286b48a8b0a042a246d994be17dc52946b98fae0c0a34ac677080918ce31985c90b964952319d1e90b8e47c2292cf5f0a35061e3728ed70a4906161cf86e507c903361cf80cd030a061c99b82dba5860dca0c2c185019a0e7c0c395630eb1061e0c280cd0a363b5c7af8868830b03341cf8187030a1ba41cf828d05b60e641f283dd25d22e3a0c3c0cd0c66061c99b46338dd20e7c1b6867925ce557c08bc39f022e0f7a316cebb132906161b981850eb118866d583550a4917463728ee9272219e42428e6106d5126e1cf8ee9031219e41b640cd97760334359849b0a35049641187e90249167640784c8893703342ce839f09361acc1cf828d0ba11676066839f0b3a36ac005835500020a6414a8329050917461cc85148b3b097c12b859d0199173e30a8fd68b3b1acc28a80ad05564fc2066c3cd019915161cf83530d5a1f4a08bc36d022e06322a0c037006a415a293c2971faa0f72292cfd907b9135633583dc893706241b944858dd6276a206c61b1fe10fb69e08404840b1a0c20240cd840a146c76b83ed081a3d7c066863b1ad644f450a8c2508c305446a143ed881a3d7c0668ed729d618ec1f693a10bee4e2c92f43ed8c760fb4883913c881b3d7c6df8df71462033462581511dae0fb631d912b227908161028511248d0f8614f8b588767239c564420595621b9493d8ed70c7608143728169073e0ecc53d8ee307ba0dcc0c082c7050e046c56383e119150ece372839f06ca0eca1f0c61915d10ece548915d07c9081676b863b0a8a38a43728169073e3ba433c8dab06da061c0c4817d07ca46a4819913d26e6039c0f190ab131608121b8c57706cb036c1e542e386d60db402b92b085c3379c37c8df285b7061475042b780b236b4154c02d0281098e3608f5c824b035c09282b705520b6c13185cf0a822ae216dcd910a822aba15bc53f0a8e2b5456685cf159d0aa61b28ab284c7367469d85cf1b2d071e9508a64837b06f42a38a66837b298c2a08b44824b1a544e585412a41047e6ae89091189042e92d87bf0db1011e555917b0e5d004600880471891004608580110a0a011c1af81bd02160044359811f015a011c08581bd1822071c61f8c4b160e1a5418b81251cb1071e6e186c10d163e8c62b8c4f0d6e208c3839357189506f60de81bf808e31120dec011021614140858047002202b46198c3f0d2a4af4205850f1849068611e915682171b5c023c10b037a011c34b8011015a343435b881d0f362eec1068139074e32cc48381d88217011c5e880ad021616ac6868cb30d2e1adc40e878724c6209c3d9879b11ca071a085c047177606f40858697034202b435b881d0f36011c008820d02720e9c0ec818f177a33640d08697015a1adc40e879b0216004409c81bd041a0e9c0ec818f177a12fc023800127b20c7c670823d1de2339a085c01102d2011c0df81a117a202b49e886970d6e209c3d9881d0f360b8c34b80ad0d6e20743cd881b0f1e0d1497693d1008601849f7824111262c8c1d78bbd24d25174382837d1e7e0b9c15487f50ee2164c085948e84970eec87641c78d2e1adc41387b3103a1e6c9e8834525da010c1d792690c420f420dfc1bf008e2eea0dfc1a10d2e02b435b881d002206f40238787037e393434b80ad0d6e20743cd818f177a011c65941bf824204e44ae41bd808e2a920d0c0471a1904ae04b809305c1041e30880970126220416f40478256011c2828010808f041c02382db0002071a083c047074e04ac008820d0272076466481df020e3eba0adc3a724a104ae928812b056e011a095c04705b600440959251015a06841b8412ba4a2041e008956f008f041c94f810702b60b6c05693d1047a041c023935f038d041e00882db008e04ac08381bd17a6098c5eb41bd8d66047e28780c6820f04ac00880470b560b6c05681690a1e29e40de811f020e1a5c39e4107835a041a0dec6970d6e208c383892b0a4e1bf20dcd2fd175904ae0959250820f041c58c412b9422011c16d80ad035a16ac0088169020e049e6568543193d041e9e886970d6e20743c392d900860d1440d878f0f36260c1d78bbd090a0df40848227049618cc097404785b600440dc812b253e02b40b4857b12de1a5c35b881d0f0e4b649e8804310361e3c1a28061104e1ecc3fe879b0b2a4af437f8047275e))) (q (ReplayFast.packedGroup 6 0x1b8c28194f329d6001c1e2868d0c2a1b7411242cf912e0aae543924284e3004492342618f4a146c928800704c205247fd4261878a089611282a11c6909562fd85f914a10896400883d077655920c2d1ff07d904b673f8093012a25fc43a8e811081045e1e2821d10ea3a044ee400990ea00241544113819e0a1200fc5170a3a1a9c97340098eee17b44554007800e002428780cc8013002454580068013001c066808524a204e42848224800f033400384bd073e001c3468009105a21ec1b6867f0dd64e72004c007019a002400f87611d5e325200fc01f04be001c066800906ce08f41cf86eb0a020b8c2a2811307ba0a1c1c44009800e2624096839f000e1bac00f8009051a0f7412f811681bf08f406f412d873e001c375801f00120a341ee8485129a0d9446582890bc211a40664117847a044e1d680de8013001c1cf86eb00120f741e58309052d037e4b788b1139a1be44e34009803e097400381410226043c1cf80090dd6160c24d401f800e0e7c066868d1b56002c33f86790d062624274808105320e7c005944f073e002c0038dab0d0a262437583df025a160c004c53510cd001e1cf80cd000e247c0c2800700120e7c1b686791dd21462004c39f000e0db41ab825504ae247c425825d108e097c06684390012007c3d3944f0eda13743bc401f819a0e7c12a824f04ae097c12e8007123e0db4425884706ae002433c8ee908721a0c342823d003e0ad43b68779080e0b3c31d87bf0c764ce49f9881d097e1e6c2db83fd00db4e9c3a2401f8872178c13091e2801319e40048ee90885002633c8ee908721a0c342823d00121e9c7bf801e80133ba421c823d001204ec8f1801f95624ce421e400986521ae2003c0091ebe14640038e9b1b05001e12a8009019a001c1cf92910eb2130410d83c1049e0b6c036400780123d7c28c80091ebe001c0418dd8800f033412a824f04ba0024928813505c20f041818257075a1abc2728f5f06ce097c11e84550d1a001c155838f050e0a2400f868123f216a40148839087213fc37884a70846360c26582a90a3e037c08b875104e201f4387934929a6496200fc3ad073e1a3478587b925fa024c0ed83d9003e366c860933b21f62b62155c68d09ea514c8fc82ad1b05001e31d8007051a0aaa181c44117660a042f085a504621902170c25500121abc1b3877b025a0e3427a88c0803f267c4d2899d003e268a004c39f019a00240c2c52915850026170825504ae212c127925100da1354004836704ba1a346c186c109c6120c0968303030a0dc43588f270a650b8617080cd0a0e3762170d2511b06095426a80090d66097412b884b049e1e7c036836704be08f434680ad05c23a64299812d0a9613cc181845300250b8605693f310461c1c40e879b26721b0479684f317da04b418183ad07fa0b843258aa50c322ea2170c0ad1cbe0b821fec0ad07fa37842a18e5f1b651376237829689ab253412a92510e4204d4066824f04ba3b5c21d84630a31120e99e853488c71e7c45d86ab04c227ea229c3ad04be4fcc7d2881d097e118c3ff866a888702b4558443d9536397c55a4009887a253412a80090e420ce419485191dd219dc6c185d501ba04b42418538887b253412a80090e420ce419482db9b061bec42e42a9a062469c0b7913a80130b6c00482a9087a3b5c3b38452887b146416dc009129a0ce419480cd087a0372004c0090a321d9c73a4009801213cc12a894d05522864421400984aa0ca41438257073e097c4a682a910862a3c08982db04ba1a3427f833906520a34221800925a613a224dd44f07bd110e25680dc85b71aac2f0902309fd0aa612a825d055109561cf8373197a0952167c0ad1bb1095612a833b0531095614c94d9065203346d5894d06ae49445658771065219e4774868508761d6c09d8518830f12a473a40cd84aa061c066839f090a1414166ce61010e012c1b94255830e033412a94d9123e0a244e8886084ab49440c3839f04aa082c09c956f134d09564a6852b0036061c1cf82db010e033c19c83cb0605061e066839f0d1a126c0c394d9162a110c10886eb0ab6095436282cd285d09562ad8eaf123e04d4a6c839f0d1a2b7c12a8659059e173a221c187093643347af851c830f126c0c3855b0ec20bfc06685051d5e0e7c295848509aa00b426e80dd26021db42b684431f55135624d81870ab61d8417f80cd0a0a3abc1cf852b090a00b426e80dd0eda15b422184ff11ae19d420a9394830f253426a849b2ade135424d839f0a56095c197802f030d19ae7118fa51c49135626a849b073e19ac105813927b20c0c1f2948900a64f9c1e5477980361a0c33c8685272a13fc8368a98830f061c28e44d589aa126c60a866b819a14743538ee889ab19ac26a421f843e44c23a2cc61199a387c5b58edd1c4919ae1b3867909360e7c12e8ee90a3a082c16681de8c43102c5a144d5893609cc33c93d91dd2147224dc39f093619fc1b5825f09a9149e40188d089ab0e7c92886eb093619fc1b584d50012126c06692510a0619ac3608db10cf619cc19491550556177448e449ba4a2126c1cf86eb0b160f9224dc49b24a2033428286af06a653641cf82e3050e0e3a24dc62104ae188492886eb019a0e7c425877907320f943a2849b06da1a1433c835706aa234437580cd073e210c22385268937) (q (ReplayFast.packedGroup 6 0x263430a412d912e0f1410c4113800e004401681130a1a225c1e280bb0431044e016868d025a53ac37181850dba044c43d86148227002405d802d025a061434686e30dba53ac00d802f0272044c12b8614832306546618532830b04b40168511005a04b4a75818510f60db433f93fc830b00b409694eb000e0f14430818518160b8c1da93fc830b00b409686830d0a140ca7580bb027710540c2412d817618ec0038011078a0b3a089c2b712a2044c16640bb800e002405d852b000a0f149208e930a7502ee004813b017630540168e9d0322001c09d8c0b001209cc11880bb005a3a7460a836d29ca08940088897045a0f143468cbd076a0a5c13f87c9025a0a842c6939c84630a1c2f0819f06e104ee01680bb001204ecab78139041a209209dc02d1d3a0024003813b0a56035406980110c820b6a09dc0bb005a3a7409d81918876146a09dc75b1efe0c2c8aa8685204614cc0168e9d000e00449f040bb805a002428180070d1a02ec6058273182a0db4127825d026a175c0c8852b04624bf404980cb01a6076c1a0824908824fdc70c813a84931aac5ce8526832300a42238462827700440c840bb805a1414004802d0d560d542818007027614ac12480cb08820b3405d8e1900220b6a09dc6ab0d0a0d5c4fd844721d20c2c09d436793f2057c2b4852b07f614145b9424986aa1a142958015012639fc4688852805b0024003802d04910b6e0028099012e0f144e488970c09064604b83c51392226c48289d5139e225c62f402d805a064400383c505b6075c97386a5248608266ed92bb0c4e2a92102d27524da116c81e406d9be20f8465b404186e644ac89f402d805e00b402084c5041200bc01683f307fe4e5c0038191078a0ad4036802d005e010426282db040a08f420042db800e0b8a104c257040b11a415b4041805a00240c8843b088e1454222844708760ffc00d80290d4a177c28b827f2ade04e49ec820915320a24665818c805b00bc262820507da00b412b846f056d00b6016802f098a00a410287df0c2a00241f681d70a0e0fdc00383c505b602d434685131e6e0adc02088390d7a1b52020c0070cf20d9c35f9389073e4bf4a448533273601021f6c20507f2001c0088191229a3762102c00905b608141398007181606441f6825f047a00bc15a83c507fa01b4200cddb02ce1be495d43fd91561ddc0b3908b15490fb62d286950bb90816342820485b7075c0c88403229a131423882da80db01b46f042db894639d42da889e832300240038191049314ac20d932483230644259802f1c3209240eb92e70cf21a941b694510c8a196c2a94249832200bc70c80090966092431d8f590c8210ec4cd830118120a5c3658f4d0272088c0c594888493064431d843b088e14520cac09907f614aa0c8c19103ae065497386770d4e360c29984b50aed06560eb94eb032200240ca82db182a04e434286830a2610542028ecd10e106560eb94eb000e0f140c880b500120fb41248947083a069c01483f707f20ff412b819504ae001c34686a50bc620fc18583670c82067c8119435008214cca1143fd83ae0fb4a7580090322001c1e280b50492251c20e83f708de0a541859023295d092600383fd04e60db412e81350492100433b84230bc618ea211c30b0f91092633a863b0d7e0924484440184e60974127868d080a1a1c29582310d4a034c31f43fd800e1a1433c86830d7e1014124852a87db075ca758191001210540039391049214ac31d8c310a2d0f7606780d10c850e7ea1a92fd1cee14ca1b8c3010681075e003839e832b11bc49a864311fa227a0c8c009032a305433c819125ce075a0c8c009032a3054ab780990a56006c257800706e2145404281910c76249c26089b9052d0646ab78f7f04fe1bc40c843718012065409c956f013214ac00d84af0a121bc440c81de832b065400480990a5600bc93c88b91816075e33c8f23095e4cc431d41958012026429584af1e46001c346819506e2075c23985190d4a0b8c6ed92bb25d62a921ecc3d91041075e3468f23001202642958195000e075c1cfc0111bb10dc600d802f0132004c9b441d788020fd41b886a70d821cf20cac009013214ac00d8f23000e0e7c83683dd08e21bc40ca892705320d9c0eb43dd803e18ec33c84af26610e7e33c84af1e460e7c28c92e70c7619e499843d998260eeca208c80873f19e400480990a5610040168d9886e737dc8838df286e31a9c9f442ab9bea186c6fc42618556378a004c00924a214441304303aa7637d2171c83d124a320a16dc25d1cd90ade14c84d905290aae2058d8c80130024928850d04c109560038010844b2a3c0b142198c760aaa096ca5b1412297c4f78c5f14c1002600480f90599046e12a86d88013001c1e28009002a00940658219028204b2004d2510012162c43d8c0b0d0a001c1e2925104c2140ca79857f023614d41124261800e09c20a6d231107a0edc1af4009a4a2162c003925100120dcc1b6825f0cf20d5c0a685030dc64b9c0b1899b12fe21d406f414d80120db41ab8373049e097401892510a361db41b686790d0a25fc71a856902be0fec27f400984c253ac15b826124a21b8c4cd850329e653ac00382db25ce19e41b5825d01720504016844f0a920f14004823b05420b84526814d147610ac85742e18bda28b216dc26124a2) (ReplayFast.packedGroup 6 0x13c28d8215047509266da9355082e215c1fb956684770a3ca7f818c81df03bc2de42199b6a22b443341a7834e086436b41a7847602b410c81a700221b043a686970d6e208c0b38aa50b5a376a11dcd830433069c4c4801083af363c8a88c9e834f00440c8d12f03210656000929e832322c405689c7177605e6305932a82b70bac1e7831a82b30f64428842b0eed050635d881b251e208c383881d0ffa06540c881a6827b1b9c36e40a39b1a028c5ac41358e92004a077c1a526f5002e23f92cd19fd00262a18b42800f1c243ca400180160004355800700120d4c140838b1236002c1a980070d560a041c58e5109a60862000c00b0002266c35286cd00120d4c140928725d204340be94788003002c003868d00120d4c35682810716394400080ef1606056410c891b049e138c08f40ef8002001c00580090d5a0d4c140838b250e39443468bb729fa4dea000c00900024334077400180160024356835305020004a3c80250d460eca077c0010765002e346800701de0e9c00489c306a64334660800b027a04d412781d702f21aa4283815b04761b0442f84db1e5a14cc27a814107b6216a11dc00700120d4c07790cd074e330409e81d7138604d40bc85031b05056e144815b010d05e6354947904fa1bc41e3838d29fa05e40ed41d780023764077868d000200241a983a728b64334005824f03ae12f4077800900020e9ca2d868d13864f8430a86c11fad075e28d93e103ae3762102c6a91d0903be11d80ef00124944288850d040908ee077850324a108de1308d50840b1aa435f86e30a2d050614b9433102902ee05d8e3a8267415c7d9816d20c10286050845b1ec9042e00c828481df491c000c00113860022000c00104be0954a2d86d301de170433a835304e6001c10c827d10ce4dec1e3822f071903be000825f04aa1e8ca2d86c706a609cc34681410266042c02c842526aa19dc42b80ee8283000412f82550f4601641a98273000e050408694e309f1042e7708b3c80030004085415ba8c20e2a092ce510169042e346800906a6049411e824f04ba042c04186af02b608140ebcf0b23f2057a0adcd832a82376c34881d68217049412e824f047a0024041869f02b64b2434f86b5103a206c3fe928f02b637746f289670216377a0adc6b5103a12fc72f8c3d1bcd0496004808306a6001c34687a304e608ec004835304e6020c0ad823724a212f4092423784921acc11b424980120d4c13989e102b508ee357821904f208ecab2888313ae0ec44eb8bbb223a4b4211dcf0b23f2359211bc2370a35049634f8125177508de00487a302660d4c139800702fa08dc23995670f120f1c4d04237977625bc4e690e1138d08c62829250844b0a1c32e421986a609cc1a9838b000e1e8ca198218843b1be4a6e87a884330e3c83c828e82b70004004835302b609cc11e8083040a001c004808302b633041a98273049e04f410c821d26563c3471b421d903a208c40d87fd0e0e4a3c10e82251a4a32145968d211ade348a112c2251c62335c3868e32844b08944d58e390217138c0854225a83a187c9c18b1e843b38dc7208cdf16ee35bc71e4219800e08f404182190d6a397c40e8827097e1ecc61e8e491c8a33845bc894f1a55086632f8ede840b4b443f292c883af1ad440e84bf1cbe16cc61e89b3137d056e00080070012020c0ad41a79bee01046138cb4832b0bd4686419180824e0c58c8b53283a2d6a0adc6bb10364a3c4118707138e48c445889cd0c3e50749c18b18829b2a342a38c9e827312844a94117a52a273430f88b0822750f411b40efaace219a065c1bb1fcd02e62529508805b0edc72140218ba21cc47e64009801200b428880ee8013008409c800904be4bd4341836e8013032c00483a5074e02e477a8139000e069c089850d0a0e08740b1846f12fe069408b41138042032c25e81d6819702e4089872b082a4d5412f82b6817300241d3802113c2032a05bc0b9119202da065c0210e6a04e40898009074e1b3400380cb25ce1a9c33c836f272247fc0a68185078a056a0c2c4c31cc1056e920815b142a059410f415b82b640d422d926082b7117422b90368277279c13040cb800e00241d382e3078a48e448582e3019504e60048007074e00b409c850d04e104e600483a71d4e0da408980211192493415b40df809e021a010c0070012008408983a7029a097c06f402181de0024366813900420dba09cccbd0012044c01680ef074e144475382b6825b016457740ef800e03ba089c007005a3a74077c009074e09c2065c26112de088420583870bf2032c67e8c631559032e5408c3b13fe291460740bb99ba0a7c5ba402d82b6002601680bb097a00b4004868d0176032c12f8257063e04b41128007078a04e428d92e70cee19cc33c87fb06da0b8c0778191022610543298cbd0542285411d820505c22934527862714a903be01680090176032c12f831f025a04e428d92e70cea19dc09d80ef0a5504e6016800901760c7c0968e9d0a3504b60168501000e00b428180cb04be242c0088897078a105413092388227070c63940cb801200b405d836b0cf24b9c065831f1fed032e004802d01760dac33c92e7000e0044342836727c102ee05d802d000e0f14008863b0196143416740cb801200b4089852b1d6a03540658007002202ec09694eb2342))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc81094bc81b304dc6ed81fd03e6041c09b932b10361e3c40e879b057208240b386d70a86075c64f83bb21aa537c06c4209a656206c3c788230e0e20743cd8c4302ce32b49ab83bb29be03648a841fd826e28420f9c1f3026f04dc4a48116826f04dc08b820903f904de08b8107026e1d82104c3291d5e12da0fec1170a460e8c1cc821108e20f2c184901f052504de1b2859c820f045c1d181370c220cd4a218617020e313c34b8df3256a54b2083c6170b56045c1d181070c220cd4995929510460eb495a914f17a2312444c88a71d960d143b482c319c104de09b84bd03e728449f7800980122d3a0e3d3ef163104de08b81c704ee083c09b85ab07a61a4499586d710361e3c0f98ecb06960eec30b820906f609ac21a41f38d2232cc1c392bc838f045c19d85231d5e53c4359851b041e0d94078815f090e248c8d28c7c826f04dc5eb41178002045a0decc3d233a1f8a08bc0ad022d069e1e68010829b0d1c57341398342011a08bc047047a02de8ab929e808f045c00089c70272053404180b7253e48c499588270f6620743cd8787155a011c64f413980024a7c0a680b7010648c49f785471776271c546886f10e61a448c083b10afa0a8c7d292950e0a079c30d8138834b2e9c9f78b28829b004405bc0b724a105261108a14816f02dc08bc11112dd02de0a480b701065364375814d065e18d41d691fd022e271a0a6c14d253d064619d91fc829304444b780b70322020c0a6814883230cec37586110ed20e8431a8485115e0c120a4c0b729b24a7a05bc0b702221a4c0a4414da7de071a0a4c14906be2eec34b86b710461c1c325861b138d052605b88b082830ce41948fd101b902de056833b016e1da484f84bd17622df205bc14106760524aa98551070a11e414c922d016e0a448e590a91e660eb4186861705f21764160913b252a141492e932f24a505260008111138e25bc348814902990576757827482b706b421b41578d3215d20a6c88f160e3e8494f4141828249420a4cd73253d050625e811107a600044b7929f139a4fbc3108ec8826f4fbc5ad41359daa153a098c40b1aa503c607881a4822301fc4958023834e008c03f935f23fa0a04984829501ee0dc203fc111026a01fc1d480230d6604dc3768130826f044403f8149026a0e544268264826b008c09a935d026d04d601180ad028204440a4841300fe4bd4a5086830cea360c3458383011204d20a4c6b3022202b412a807e8263098c6c14125815e4812088c14d263611ac35981250a3601fc10681690d6602b40888125029a04c415c863b0af63c7c96892cb0c3e056c8d4413187520e0c1318157029204c428d41498752184c0a44131841a0ea4131815707064d54098885709c61604299415ba52a41c47e081f302b505360118111026f02b40a04131826e13b2092c11100fe008c00080ad0282184c2e186130262521c6da8505294a4bf4501858d024a26ea098c3a90c260e0c74d815f04c614142c68131029325dc2d18749015e07ba098cfe116ce077a088c07f0d6612f406340ef82da445203fc02301de1a7c056807f0d6e206c94789c7246222c44e6941d029903be088807f85ba008c00080ad00fe03bc0a19231177622c44e68619119a0c5c31d888f221504469288bbb116227340fe886681df4944307868b0002008c43383ab027901fe928850f015a03bc118807e81df4d7492880ad01de1a2c97a867b0d0619d42128015009e0a6425d855481df141403fc69f0d6a208c38388b1138e3dbc4e64023834e000403f8191074603bc2cf9365173e17943568be500464c841298111012a024c7488e5a82231044345884502221f7a08ec3a304160f92011c6cb0d8a1044356859f07461a2c7468e5b118a21143ae811127124bf43ef85d700460a0c1c940ef834e03bc1278e5481df01fc0c883a3034e02b408e83c1225e04c418883d71d0e12dc0774131823a44bc1d681910ab6059c6ed9169257504760c881a70ec2000403f811d02620c441d19291015a03ba098c3a3053226c404085bd1cb6218c0988383021a4c7c54c411d80fe02b4287811d1ac20c44077411da9e20642078d2fd1266047203fc219065e1acc03f80c70432069c0a486ad05024d9407884de82931acc03f80c704320c440d380ad06720ca40778eaf01ba06940a4856d0946129442e912325f905263b083ad0d66031c34f86b510461c1c0a4815c834b08441d1890e82bb19446fb414980824a52077c167154a4e4c6ed407f80fe4d7c10c8311015a03ba078c6ad05024c241948f4308921902077cbbb11624e4c4e3407f84320cbc92881a7043201fc15980f1015a1acc28d815d037901fe928821900fe1bac10a80ef10ce069414585bf04ae05249bd41a580fe069c14a8183292e16fa077c3df0da6170a03fd25100fe08546da81a504320f5c15980f1034e02b407781bd9e2e06f2077c15d266a05844d0407f834e1acc11d807f0da636d4077886680ff00042ed86eb07be095c03f824910cd095e14a8f33031908660d391fd0431094e1ac9040849f50f45f28253060a24ea10cc24f043202b43598255818e1aec411870702ce2a9484292ba849f494410cc55b04310476108811d12f108660d386b304321b4c1cc823b90ce146c0aec6af115a057447742198b86156c43382190002176c0d386b30492) (q (ReplayFast.packedGroup 6 0x496009826700461b5c00483d10f5a1e6c044caa51f5a049a02ec6a1076e187c7a740238026099c0048023000a020c6ec8bf702ce0c5c6ed805d2a82097c95d861f0d323d3c1d8812680bb008c0418dd917ee059c6c180130bd217dc95d805d269d008e0008a110026099c00480231bb22fdc0b383170112550440987ad07a2049c1d88dda811300240098267000228440118dd917ee059c18b8d83057248b40448ddb04be4aec11094028047002415c86b30045004e00482b900261acc0008a11027e020c011c125024e4fbc40e95410f0e29b4011413f8002284400482b90026036436b9541025753bc011411f853e044a009c2a3024e004c6ec834724a2360c360874d00121b940b38ddb154a0a7c08983bb24f61b5a009c0132a81044e30d83970c121e8432f883b17d1004e6ec8f5f0dae0d1409380130776376a009caa50012090c14f8a928013004c0048ddb24a2360c36081132092059c55283a30dca3d74aa085951dae199c19792bb075a17a40de8271047a09ac1484113800237640898083024a20743cd8787024e49441d18a11068e505411e82f91bb2044c0418125103a1e1c0938a11282a08f419781112a82376c40d928f24a20e8c0b38aa50d222fa413d813e8227036408f4013802600240898125103a099c6ec92510752049c6ed83b10afa07d40eb82a2824b1aec6ec41139bb2099c089811f860a5502089c0830dae17ac09383811bb5004e0098008810320cc0fa81d680bb144c28382488063020402e40139b060d8c0b38aa500264aec08f86d71bb649441c18041011200c49a782652a8217a475e869d106e2fa41dd83b718fd00c622a84c480271a94009943d00621a042d385a5201e044c06d812509e215da092c2cf0a6500c62ef85e309663d62009c11f00024944018941300261a14ab8835d0a6608d41674013a4a2047c018941301121a943448125002609646104013824a494408f8031011224ac35280010d821a24552954102ce1b5c5088ddb0b2a1a741a2861b02561a1c00984d1015e205c16c880b0622193a095d4130d4a0ea40cf8908806304ac0188125849a2b5a018c0890d4a0ea434481250b4a4dec0d180310f02067e057930d03dd04961d486c10d0e004c29780af04b2451c9cf8d7905b204947f5412b81120004095838306b904ae34186a50032093411a936b0bbe0a0c0cf83310aee0a4c220850b010d047e0b3811f0256096caa0412b823e49441d495410706184c495931b1a0204ac95d80410c761f7c92f85f1269d047e55286a90d1249441058383049a096411e86c10112376c271878104320d0c08f81fc843300045088e831e1e17dc95d93cf269d082e1058ddb0c360d9c140821904ad0d9e95d863b0bd2497a105c20b078d0d962ca90f70cc218221b1c00924a241243608d8286b70c5c96043598d4a1aac28d4357942a2a8c0948bb486ab21143e642dd8d3a0b721a9c0e70f7507e60008bd0814f0fac2488dfd0e36029a0fbc1f903ee201a19ac46b26b90c860008bb4863f0ce419d84a7063e1d84265431f86423abc06a84ca837b189c0de431b85b64f4218cc3bb0c110c2614f87030e5d0c1612d811085f34a44580876885eb1d640c5886885c3020c6b942dd92960eec86242db847a044216bc0ad27250b3e24384af11b1054e0818152859b150403b42c780ca024424b93b68587077c0ed810f29f50b0606c8010856740b4817852d1fd90a8e0008a10854307d4a3d42958c1e34049ae804f0af2033ca5b427d848600045c9427b875a26c2029c0531cfa3c7416b858482b3116c300400da6da4d24273849d001a415205ac3c5016a11cc1da81590ec9098e6b481311a810346228844f01a223fa127ca1d14b210ac521420f8952190a03fc20f04fa149422a89af097a098c127808304f601fc146855b028643e4139863b24bd09ee8f78375052e0a5481882c7242e11fc9a8870f222220ac854422d845a0c62078c48501e1093e7af824f135d083e7af89af0dd609ec0a18949041e414c078427b935e149464a827b04fa26bc37585251ebe0f343b0863505420cec159838929fa0a8c98e802b02c10a8604086eb0c6a0e240b0802b04d20a4213dc27d135e149464a86eb1ebe0f343b083890c6a53f413d833b05420a8c159ca771e2227642f9888f1b424a7a151c37521ce43bc86783e321d50a86163829484f71bac31a827b071109f64d7852504fa12da147c2a70bcd0a0e25a872684f70a3c0b0802b002e09a213bd1e9093a47b213ac083252909ce2f989d90c3e39ea138c6991fd1098e34586ad199e0a042cf930921b22eda128c59f26120a0449c84b3091a0a042cf86ad0d164c2486c90b9127212cc8fe825107e616eca8a89b084bf1aa435f86cb1e061794361859f0d120a047a190b907e6094212ec5950c360d8a12bc281071250dc48c957c841b0a04000820d1c3653ec14a42558d961b4c1f24253a9fa120a127d24727c2083e2ad8329041e1232124c6c105020924a7e84830d521a243408685176d0926140928707124bec537420d86b60434106423b90124e0a118ca1104860022110c3dd06e108665c38294841f15ac26d84b70a350836140928680af015c134420b84fa09ea104c40b19f907f610e92ba83e700ac1ac827928f1075e3c3879b020d036600080ad01b104de339910e820f) (ReplayFast.packedGroup 6 0x4c3c39c93bd09263be201ed1e9094604ac7948f2b007a402c23894cd0992131c8f68051211e01249b88fa309f900f601e91e9006a439c001806f01ce022c387871526921d5c02c81ad0376423ca6485870a623bb48f6800d045e448202cc12b014e479c8f7875f23e2049c02c88d6814f128c001812b07ea11ac48684c723da15ec0ff408b806a2a74873403da3d207d401a90e70006457c08281af03c200f4805803701ce029c3aa8753275a4d3403b819d01163bb2053c1f523d200f480580e7006a439c8af81e1035e128c001812b040615ec26384550a7a1c7a01ed15f094600d40958471299a131c8f6803d211e0124a8d935880b3000c180830d23c201648f2408b8a3e4a9a02cc0eb1301014e08184e70aca4152028c57b049a022c24e8065006a439c001812b03ce038c0dd87bb05ca235a01ec03521ce00f4045849d00ca15ec001810503da06d42c5919301c6106406487bb0ea60ae4172934d033a1dd428f829d091622848ec404b825612a43e1403b89ce06f201ac03b00a600d44cc91e6806b0024025805120160164847803501c2000c2c5857f232647b408491eb09320fac24880a722be056409287ca82b3043c8f5804b2a1a11f2092d3ad11e5029e0d880a68213002401d805300961d1c282821880b304ac02582008077014c8f4800900960144805857f23da00ec8f3805902fa141489084e702ce350a02cc04b25a900ee004858b232615fc8f6804b00a2402c073827723d2000c22c803b00ee1c3c9a4800d05d24484272812480a70024025850f043101460c48218809701448f3804b211e073c8c981c922be078400481ad0af6000c65e900b01ce0742028c04b211e073c8c981c922be07840ea8051035a002409581db00b215ec0018f291e56039c10187550eae4eb402991b928da47841698fd680a750047948f2b11aa0b2c02991e123b209dc8a94059830e402a025c10922be072c0e99193038a402c070804b23ce016400481ad0af6000c0958f2b08d615fc2c491ed03ce076c20a820323d216ac76c8755099247bc05687f1095218cc0ac41dda3b219f48f041db88be133c2528503210e031c264410983a6464c0e2900b0096479c04d80090af6000c0c7841903b61d541d393ad1a6a445c22a8009000615fc7f08f9f23da05f41f9912123d2042482a41d38b1600220e2c04b23ce04ac0c3410da3e20bb48f0404b8096038465e900a809700240259121197a06b42bd80032016162c8c981c51e61012e00481ad0af6000c086817d288e47b4025900b0b16464c0f381d1840607163aa93ad02f7517c8f7404b821a012c0bd81fc838706249264197868a183496c4187831208c2074ca21146d02260018573147247b2001c089232605a4095858b043606b404491930b16000c8478197201605a47948f2b01d2070c0e8915f038a479c7c381d308aa119488891ef052e47a438783e9269234c40c391f083a7000c8478197201600d4070812b255a13348f684a304150716000846b1fc103a604491930b16065c80590e702da448448080e908d620641d181972016439c0b69121000605a406a84a709460714156931f03b90716000807f02c903a60449193032e402c873816d22422404001908f02d2479c074845508ca44448f7829723d21c3c00288d3091a0fa49a48633092a10ca0cbc089232605a40b0c47101d3162c00f84c48007094c04491930492073c87381d302563ca47958257201600dc84a91e90006131c26284a3095219648f591f123de47842e385568007095c0cb8089232609240e790e704ae402c84a91e908d6479c1f491ef08aa05a40b6912104a6058413b81c522be088401b808d020a024c8f080e90c4a52d400182e510fa18ca12bc16920f9094e044824d8b16464a124c089232605a40958562844302248c9816903da47b40b0c8e909ea04641298572811302248058161224205ac65e90e682c302248058169025608840b04235825605860b080170acd058623890e7025608c473091ef2372511c8f385af02c2011427284f723d209dc1f48457081e0ba2118c46f009e254414693f6844302248058169021a0004a7d408983ea05a403781711fb6439c0868919011108660008142811301bc0fa808904ee47a40b890e71fb60434073816902c2139400094a523ce3bb401d846d05d1082e05391ea83fb00040a24089a326022480541ef8376163c98741bd830644820d1d00b033f47a40b3c45b23dd04fe22e91ee825703fc07c8296824f079c0f191ed224213d4478412582fa019a044c1691fb605c427a806721cd008e27a912080273b0475f86d48013002400982670112059c18b80230dae2a941dc8126811304940008a110026099c01186d7068a00240088aa501123764093829f27561e7437087992a820cfc188860f24c6197411e861725ea16441bb412580461b5c0008a110012004c13381252a82499c3c293d70f0e1eb43c7928f057208c41a28ddb024e0edc96092e117fe4b3ca3d918521960c4c18a81e7094217247d340898026099c0448008824b000450880230dae002415c812502563762092c0090026099c01186d7027e049418b81670622067c97a935d066a168414a8416833f0024009826700461b5c09f8125062e059c30783110dc2197430b8001142208f45ff8dda827f004c13383af024d))) (q (ReplayFast.packedGroup 6 0x9f4635405f85624c7466a4059a192172c861405182522e2a025c4e713c9012607682c2808b0c3c5e8403d853e0d9201dc50d001100be017801b04d100d61d88274803f1664313801e80530edc7a740238c7a0c2c112401f853e0d2c18c400d819e0c04aad40038006003484a9192800700348c98023000605fc0b04003a016067c01a90e7006e00a400f91eb23d2000c03d402989ca00348c98023122a060408a81190b16120c0444023804600340c49192804744848f4801f23d600d48738003201600dc01481a30046534a014d12123d2139427391ed001a464c2c18f9880471f043e292bf0e3202f4a42400d807a079c00f91eb006a439c00180a723ce0114006802308aa11c4232900b23d2039c03b93ad058d008e01a90e7014e479c022803d003e47ac001802922be04140d7852d004604ba014c0a723ce00f40f3801f23d600d487380031e523cac014857b00b2423c02580e701d6402c8f0804905a63f5c168803a8097000c01a90e7003e47ac01e81e7014e479c014857b00b2423c02591212102014202cc491024501462bd800d006a439c05391e7008a007c8f5803d0932079c2a580910006402c02f8353276e06b49d6916300ee057c2998eed09c22642025c0290af6003401a90e7014e479c022801f23d600f424c81e70122000c0958103125a02cc70081ad211e139427391e924022642014c029098900ee0e693f8805300a4006803521ce029c8f38045003e47ac01e849903ce0244001900b01ce519a014c0a723ce00f400f91eb000600a425484a50076423c24880590306287a01dd1e923ce007c8f58499006a439c00190810446448401f9179020605f48f785e1027500a609584c680471ccc86d400d801a402c02584710256139401191e913220b942528028804700f401a84e70076008a006c0bf006a439c05391e7008a007c8f5803d0932000c045845500ee1c3c23291e9077a0034890805123de478400288d30c65022e05391e7027e029c02584e505ca479c01e812b011647a42528991005300a406e408b800600d48738045017e01dc38782e5003e47ac24c8421077a00342e2912100a247840848657041d012e05f803521ce029c8f38045003e47ac001804b2242022c8058099018247a47768166818313dc09f8d42813300d487380a723ce011400f91eb007a1264001845500ee1c3c9a482e908ca47a2045c4710096448401e854b003e00d4873808b020204148af931f055a3cf2045c04b224201448f0828d2372030405f80a723ce00f40f3801f23d600d487380030256022c8ec82f105e6089c8f291f109720b5424f8757012a024c2bd906b0405022e025912100a2478417280a723ce007c8f5803521ce025c46991f1054e47a4840908f092247bc77c856f0ebd014609582eb05ce0bb48f291d923e2025c16a404b8182007c8f580a723ce0fac01a90e7008a00f40f380910006040c98789210116402c028908f0132012c8f0409980920a348dc82270131012e17582e705da47948ec804b23e1022e95f87150115029e0929121006a439c01e80c5261e34d43aa80c30006038c05f8f310af6029c22a801f23d604ac028908f28021314263833309520432071c03d024a4484062803521ce040c0538455003e47ac24c81e70122000c7948f2b1c02416407180e723c2423c8058049280239f416983330e01031627284e70189049605388dd201647bc22d91e909ee133a062c4cf23d1029e061812522be025405380c511ba402a062c01f23d600f424c81e7006a439c001812b00be00dc07380770e1e1c549a487b512261d5c172820301ba12a425291f123d20fbca6995070a9a18a424040a7807a00d487380032242029c805803701ce01dc387936d001a0312053c46b003e47ac095804f0e5601648478587014e350c193850b1e6e031c2624125807a007c8f5803521ce000c082852d0e3e436c805874b0e5634d40c1912120aa031698791e909ca133a061c03521ce06b40dd8587211d02ce24880b2807b00f48f640998592476201ec12b299611ac00f91eb007a47a424b80650122000c09591e7094e11c480591ef01ce0ef4a2f80050c661c3c09387c705ca037201ec12b09e212c42bf8465099a331c11c8514804708d4890401f803e464c251803d07f6121a00fc03521ce04948f3804502563ca4795801f211e128c2c590951fde132c8f4845508e247bc04c91f100461d7a04cc4a30caa194c81f9201090d008e80580032aad007e011818b0946162c238801f22b9008e04c809b024a479c001900b01c2008c27891ed02b24afc38a817a8047402c272812523ce00d4873800323d23bb4166870f26924db417480c504ee52140114099824a061c0c48099018506260c58160830f04948f3803521ce000c08a9121020615c48f688f923d209dc82a84e70e821f14174845723dd05f682a84e70e821f141744115822a24520b3c7b700ed056601a90e70006139427b955d2241049623584ab094600f47f79192821318cc8f740c3806a439c8af81b520160414001812b08963bb488b870f0e22030c9de8109033a147c9e04109806a439c0da812b03da07ac8f691e5095a1f0c3de81dc80b3448402881e3006a439c00180a723ce1244091857b08e20162053c4e52242133c8f494cd2951016609588c3227252b2028c03521ce) (q (ReplayFast.packedGroup 6 0x172c5ae800305120222085c0ed10ca02ac2e385cb1c96000ca28830b0216021a08ac0ed01a2042408d811516122fec62a886501560a7c2e589610512000a08dc0ed180631bc586829f12c2046607c8e60822b03b4084811518562c3c21580aa822b03b40848115160a2c4c215862724a649542f69451161639840444115815610ac612410397a2040c5c48b8517222bc44cb8b8c82072f440818151225a44d4892906315f60af42158af2821b3b5c5fb8ac2821308cc116410397b22f6c57b801f17350406280800881df046c50a40e99d623acc36a400782a205d4003837e81c704d493340519402014454140e196c6189c5b040cf8bd217b46a740cb80022f4a064c1f304d1031e59f85ed16e90316181953f2a8d030e5e880ad1d8503060008bce817f15ec00440bd815a05e2053c5f50c95028e0f4950e80f330946a480790143081400440799aa2029c0508305014601e405240a79aa2020c088823d28423242052c0830d7501e60508d4f103a208c3c38707014a020c64e8c7b162e0c5c9c180790c2e4c2464b40a585b65052051cd4f127e32745a08d7704a20a7c37a8d7081432fdc06380211359026681c8d4281171a8430f83b7047501e630f85ef1f8101de73c80759f2e11647c7405981c2385c03c405594ee045c788405380ee2c42027c23d008d00e6281800880470024010c4bd141602640528099040a1b9c307809900724bd405384bd0046014c05192a70116028420b83e7004201d428186b3009e15fc2c585ab0c8e00047f0805500b217f43f99349017a116c7e48fcb0ff23ef205ec421142a17fc61481511ee501662e5842b00b2435c7e1816f142901566a1845b1f923f0c2e580c080a70264307803925ea1b9c0528053004749ec0114053897a0264053804f0146140c95380a100a6029401080751a86116c02a80e9147a172c8094055897a02640538055014336d405e405380ea026405180a500a610ac06280558242013c2c5897e80a712f409080a3009e162c4bf8a14804301d430780390116029c95380990a06028c02784bd0afe162c2bd80a50142105c1f390f900aa008402980c9017e030c93f40c988560316523853f1449030e273914880a7014c6a140559b6a140c02a405380ca00840748a3d147e215493f91b5209a452421481e7006e039c0818e0100a6055c136892081670d5c73d842b144d0296373899a80eb0264373899b097a026428191ff014201d40538db5009e1c4c30780390116026428180a30b161a2c2bd8bf7234640ac0b18037226a3f5c73e80cb2145028605380a3097a00047f040758132140c25e805fa3fe43ca01cc0a70132140c05184bd1b6a00e402ac20502c500e605280a701321a2c33d8683097a19d421280550dce36d42d08f9f0b3e140c67285b90b461acc051804f0afe162c2bd80b300be415c01c80751f963ef427380c10b96171c7e180a11f9d03067018dfb08ee364a03ac5ab0c8e21b201cc57b1f8e437c86390e502de00e405f405f8af61b9c307858b0afe013c05180990a06168c2cf80a70b7212f467286750b423e7c345867b0d0610940198055014a02cc6da86b30b56017c03a80c11ffa05ac7ee40c182e203ba03ac57b0dce16ac307858b0afe12f402780a301321acc28185a30b3e029c2dc8ce50b423e7c6da868b0cf61a0c33a84250066015405280b300be191c03a817108b61f740994075814a15ec37385ab0c1e162c2bf84bd009e028c04c86b30a06168c2cf80a70b7233942d08f9f1b6a1a2c33d86830cea109401980550166017c03a85cb0b8e03040b58ff90142400a060cfe51fa60286185927b050901d625e86750002029c345867b0d0610946da859f0146162c0dc8e7a80bf03a405f807500be10ac52b8a4708ee289202fcfb71ffa3f7480381bb03c6032415c82bf00be407203ac647018201d422d80c30072032c8444039807206b40d480a0818741940dd8a9d275a45143aa81fe817f285c50d8477142501d606080bf018601d44369114818721b48d740758122126427381f1231e519c03a82e50e1e1c5c9b687d102a617f41ba8f5b050a465205fd083017e41fa060ca7d01ce038484180bf89ce4182059c02101d2328c16280b3236e42fc8a580bf23ad02ce56e80b309ce42dc8d891d5017f06ec01c40b3a0d2446488f81bb1f39029604c8503097a19d400080a70d1619ec341842500aa00cc6da85a11f3e167c67292a70d66028c027857f0b1616ac2bd8325017a0294882927f236a49dc85d802122922b7405940bd8a064092052c3250c8e02f405f81ad014a116c8d69101037642d205fc0bf08b601e436f8602817f46b47f39142817b0c947ff904b1f9241147dc8fdf03ce05ac059c4e703dd029e04c860f0dce066c2dd40a582860d5c82b87dd1f91028e2888099897a031c433408ba91616f2027c4bd0c1e1a2c04585bd26ba19ec3418675009e1092045c08b051a0a2412d851104462eac28281830dce15fc2c5860f1a02017c9e084bd0c8e000c06389f70132029405180ad201a43e2052d199212606ec87540a385de08a4051909b20f6429c852906301d6079c24c8d9509ce20142e289de813302640568aed15a62adc5358477214a484c15e922a8133485c91690a910ca399417780a4811712f40c2872b26b902269ae872b053101ee319872c80ef) (ReplayFast.packedGroup 6 0x353c06793a300c6406a04cc00106ea0ae405e80a9142a001c0958ba4811704cc6a48001017a0edc0548a150116464441988350f0e1e4c93380090a0602645cb408b826a000405e81331a92022c6a786e1076e1a6403586170b92197418883d10f5a1ebc3c3879324ce51745cb4135876e0f341ba83c52481022e2f4808a82671a640118d4f0c3e04cc18b80288267008c6a781350e1620ec125813318f504d605e80cd026604d450a8137027300e46a14137868a0dd44288b48826b02a405e4133817a01ac3728ee9026e0e8c2a440cd817a00040358ba50dca3ba40318b97007204dc6a183a3207204d41e1406b864204cc6a480cd02721b4c36586c51eba01aa09cc6d30d8a04cc6a486cb1eba2cdc6a986d30d8a04cc6a480bd260e353c18b80790f9e353209ac511142904ce0998d5281030ec4040941c826704cc06680bd026a353c5fb80a9142a04ae05e8b37001204ac61282430a0611847554135826a1b2c05e927b02662cdc18b82432582309209ac0cd19e104ce0998008825f05440974133817a04cc365927a82671b4c05e86c5083e353c6a685030a22350c50a8d53019a02f46128151025604be9c294390fed0336369812f019a353c05e8ed71ad618ec77486a7184a02a46a1812f142a059489b40cd819a02f476b800705ea2852097cf5f017b354400080ad017a352416080a5103a12fc0978bd101763c22097cd51017a35240978133015a455c9f78b37047a352416080a510461c1c40e87fd097e02b46a68f091a724d5c2478d4f0ac2166a099c0ad027104be6a482c1014a207425f80ad1aee098c78440bd9aa2002405e85ab015a0c6c03c40bd8042353c0008bd1017a2efa083c57d03ea0ec408341259d16396a048c9610122381484d411d8ec20022027c04f2829031e18f811c803b05a4a52801c807700ec0958d11014a208c3838083018e343c68693571a2501ae01d80a1024a34240638d0f1652344439f806a824b00ec0958d11014a20743c38c7f00020494088412b814200ea093c29b23b9048e05288230e0e3dba01dc1231a1600ec67880c71a1e344c2f882e3203504965368ba6824703d40088d1081eb3a74004403b81ea00ec68840f581ea3044088823d0002474c5d340f59a1200ec1608d10818f002425e8cf101ea031c68840f58d1204940108d090246342c00084bd140a2e9c6788415041214440a180f50bda43fa092c0211a122ca40008ba70486049468881231a162fdc60892670f161f849d2850d19e104960008d090246342c2f581a48247002425e8cf10472344400480c7804234242fc8d131a1a0824a8c40698246029440e8787022208f4a0a80c700120d840108c91196a19848378068824700240008bd7014a00845e988230e0e020c08dd35717a104666578115838e2e62031cbbf07762e5a024c04900c5043602486f28217012423a410980924b8a081c0490ded0396024880481c3012431740d180924c5a064c97f031a28ca063c465250902ee5da840b178102c601092c8806302bc01840ab80024ada054c511001102464b08537057e4702047c66509d5023634e90d081132fa4040c081069101260248089103a02944678089103a4a2c024408980021e6c47590cb115101264ba80490011017618b805c8093012400085030a221b8c4548911109e256447590cb0f3a1e4c82d927b119d012600489750a1a14440668089011a0e8c1088049110a024404780a90d823b94216872523564bfa054c71d209224c44b6896512e2250c37f840b0bee1f9a044c089011b21cc2a3894281131434066850312b222a4048808f12f61a6c0448965004225b44b88a230ee50226046808f04864434475406b80022e9a02ac5f5019501360a1805501d1009e00a89bc800f05a43168007011202c40268027002a55841348190809b05a40038089016218b419d80a90322013403586370c7202aa058c72b1f7d02ae02682810d5a00bc13480c9108a00ac2d38355250e261c06e92ab09f6558c7c2868680d74c2403582688153001c044833b0dd205a4054865d13621bf46048467278d02a600380890c6e18e407c80dc8113001c19d8297105209fcab086fd10622d1c0b48f3303ca1d64058897e800f0cec04481690152001c37480ab0cba10c412a40ab811221a45258796815321a4525862d067602a4418876b055d02a614b827914960a643078269002a0aba044c4710c5a0424003833b079a05a407680d1023205a4076862d0212001c19d83cd011202a405680c712c202ec2f68c9b053e35d2054c169245a42a490b886522ca1df49de91cb01562dd4054872315fa2cfc0d68129081643e496a924a81a337ac056922d2152485c43282e722ca2c845bc877f0efa0a949f193bd0c46000c14480aba3961c8c0d68046800f0cec1e6864702d21acc5fb8ed725ce18b434786a710d20424037810d01a203b40b28103022a0d140558151227644b489a912520c60b9c03291650efe4f8c3f880e10b9610bc001800701ca0a240fb911a81c30af403282e7068a29a459d8b790bfa001c22b842715a207dc07240ab82d203b406881091a8603845af8cbb1c062194055829f08ae1cac90740e19a8605a40b280ed01a204240858b63163603841dd811b24aa520491d411b9112191c0b48429023648b485492172276053c072411b8bda)))) (q (q (ReplayFast.packedGroup 6 0x1dbc2c584cd0a2a12943374025855637c200ac0151cd23dac02d8f77004a3db422d846b001d00963459086802b00540068f571cd23dec7bb83bf08ba1c3c00793490ebe11947b64015801a0a5c254830b002a024c07980dc802b08ac00a8407001a1a2c36886c90d9e1a340128269060e015c0198f571cd23a3c7a080e900520af40e08058804b003436886cf24f20b7a00ac00d0d161a2414b85d91eee119448e400d80fe005418082a7005a3ddc00a800d0d1619b433486890bc6195c48e4015805600541458e68802b00bc006801523fe00bc012800d001e1a2c3448f77123a21dc1998deb0bf22dba017c66d0cd2177c016c00d00561a2c344828b1cf202b420a82371cdd00ae006802b01720094344833300862d62015c00d001e1a2c20a802980de00b403a4025801a003c00a868b0cda19a434682b9004a00bc14692b3050e3834227803e804b0ae40068015004a00a40158991003601343788e56809b003400a802b1322006c267800f009a11743788e9e809b1bc474a402b80520034007802b280200fe03b802d805a3fd4738402d88ae116c737402b9d3e3a5c22d8e568053088c7474025804a0ae4015803f001a003c345866d0cd21a2401680291f1a1174738828b0bc604ea01fc02b1f2e00b617d807f054d00ae006800f0056116c22c80291f1d00ae7bb800d001e115c210809b002a1a2c33686690da21a2434680ff005239bc78d828b0a2a070c2c585e31e5e3adc0ef8f050b9606ec9e54029801a5542012c00d0d161054012800d0d161a2411b80ad1e420afc7a840259e360afc7a3400d80fe1a240158f77009a0054012802d005203dc1458003008637ac01f800c805b00ac34480ad14650096026868900563bfc7bb8455002a0094734802901ce28cc03e80830e2a059401687571da206b405f8f30804b0094336866905164f3447a40299dfe1b4436486cf1cd200a40b8806701d1013607d8f77015a0034026843f09524a8a026c0fb1eee02b400680db055e449a01fc5cb0b923db42598f7a801b19b4334848d0aaa0374a9b800d00c500ae2878008802b005401f802b0cda19a427b85e2802b00fc00a86690ce20e3a01fc015050200aa014c0611da1005600a802b00520ca419c803f1eee0014a9b866d08921f248f1403f805619b4334807902820052016c68b0da21b2434486cf0d1a0132014c33b002b0054008802b002a01ac199833d007e0cac336848901163c547bb86470b8a1394188868b0d121a34029808117c2349c2fe802d1c861fcc7b3869d26da4d4442487bd00523ce47688eff261e065a040c6890d1a0204598408b805601ac33682870cae2ce2040c0810d122d646fc92c718990206344868d17a901ae035808100550096336866900490206196866d0cd203fc4699477068101ae00a806b06460f2203fc0051eed01ae00a806a805b1a2c344802d1a4d01ae1718f66802b00ac3368669002a034c012c0db00190056035802b0ce21b4436486cf0d1a0a0457292890aaa005401280052a92396c0a3801280f311242f1406b80560a0490180ff00d60354264406b8cda19a4469828e80c719a4338868905fe0c041c58897150e3e22030ce6902de3bfa015cf7700561a2c3448101123900ae345868d066600ac04b8093000a027c7908f511d3e0afc3b58895113a22443138fa8805700ac1958555094e0a9c337402b80561a2427b8f771eda000c2e580ad1bd5010e0568f76807f004401f40298d161a246938c6b0052390a01fc3330d161a243468005013e545c790402b851600ac284800f1cd23ddc22e845b1ed64a947b6402b86760a2c17e86d10d921b3c3468e69007e0a1400c802b028a03a43b68ed102da0f1443a8f66807f0ccc344833b1eee0bf40418deb007e13dc7b685c7124e3dea01fc671294d003e01f800f1a9500fe07a80bc8073000403f400f9aa600e40078001013100e6007803900022e5a01cc00f00c601ac01c80231a9e187c125808d106620d441d80010f361e4c3d98af3019a51ec12d920903660ea4538403987760d2c00780630d3202f46a480430072350c00080a915e6285401f81510c2e0df4a1c8e6a80870eec0458d4e807300e405e400f80c602f400780790086008c6a480a9142a04e42c983bb068a1a6481c88db02a21e4438581ab0f0e1e6c7c8883b0abe498c7678aeb09ae39ac12082f30c4e11ea021c00f00f20eec1a280630d3217146a7861f0496023441988350f0e1e6c3fe879324c61cbc575806106f60df402181b7020a089c13781e90012020428f80a308f61d2c2cc8efd02060fc47c8408181ae020459a407980c62cdc00789a900f2353c30f85c512e602061d4806b017a02048d04079817a1a24054862d007e285463d861727ca368c71f8a051511003e05e80791a9e055403180791a9e033c05e869917ee02a4316803f142a30344288617069239ac00781f5106629fc1d481d6819f05cc05e407980c601e459b408b819e406a03cc61f0c8e171403580bd0d1201e42a483a90daa020631d8f7c80f302f437189ad017a1b9437186cd12e6257c30f86990101018e095808b1a9e018c05e80791ca6090c1a1834717ea1aa410e4133862e2972095c00100c602665c480bd040a255a045c063017a2fdc00080a9142a001c15c80231a9204ac5c44063811604cc6a480010132) (q (ReplayFast.packedGroup 6 0x186c16b8cd106220c5c1d68523007500a6000800b179900560058009004200a2006c0452829002e160800d014a208c38380830016362c6c793571b11002e0058015001a029441387b310364a3c4118707103a1e6c04180010012252401d804f22ae00fc0188cb926ae32ca018c083014a20743c3879b10364a3c41387b3001a0054000800b0012252401d804f22ae00fc11e83a9024a14fc00980430e5e041c09080a510461c1c40e84bf0106002c1c18df31e12101c09880310c964f3c30b8176809f0294006800110461c1c0418bd302362f5a021c0150016010c023c9490011010e00580150752029440e879b0f0e020c01d8043196237b408380c08087005400080a5103a003441387b310364a3c41187070f3612fc0418c3d007e048c8428df2807f2f4c65a80451bed0056023823d00020052006c0010019005604180b6801b029440e800d047a020c25f8ec317a2020c0d0400d802a029440e800d002600ec000800b008e0ea43cd8787010614fc5e08d8f020e327a006c00b008e0ea4308800d00110056316800b8016005406c803f0086002400080a5103a1e1c1ea8bd1009e2c8a021c001007e005406c80a5103a020c4098bd0807f002400580150676036404180a5103a12fc761823d0ab6011a005c05516ae015401f8b8100162c8a01fc01500aa036404180a510461c1c01f86510622192c40e84bf1d864efc11e91fc807f005402a80d901061714021803e8017018400a80d9014a20743c39415048e0154397879b097e206c04183750d220194031800b007d018e34880a5103a1ff440d85950c3643f4a4793fb0a9614842688473009314cc009400b8502000c005873b15d604140244061802a000402a8aff17a2036405288230e0e020c9ab4055802a0364052881d0ffa1e6c25f808310260154030800117a2030c784861b0c3a1864122823f117e2f9c140800317463ce44db829f0ec6123c1f5956b021a11f41a881990739018600a80d90106029440e88130195015600a80d90106029440e88130196005406c80a510461c1c053401580c20054031808327de0152031c061002a018c39f8c7704860534a054063802a0152030c03b002a015403080150002018a032c597063a523a030c0150582020c8ab80a5104e1ecc40d928f10461c1c40e879b022e01145929357164501160d683b10afa45fc8c094bd1eea50b40758105209e1d3ca2587831ab21c34471401580c22c6400480650582020c0528061000200ec25f84bd001e01143108f0900290186160808300ca00244098060802b1e1c3238347282a00545ad4065903a02941604061800201160308bc50d2212f405d804480c32f5c01d80650f5e207c0528061171501961608af50c8e020c052881d103612fc9478115114a3dd4a1680350afa128418a831303ce12f4084800f0fb216c4783863080ab015403280a5104e1ecc0008bd317ae00ec08a894f15e9019602a83c505c64902031cb5b17ae1cfc6fb406186ea069a02ec61b07a21ec4383864e801b003409e405b801a2b7a02cc00d1f45014e00686d4809b056c5464043889a029201fcb7916fe048c5c0402fa3a62fe2014c0011799004e0148d050002004c95b402b8c362f42009c013015200aa016c5f1001d004e017801300463712009c01300123a740154013805a004c6e78dcb1b8e0174620402f801200bc01586e30026090c6e78dcb06b649ec620402f805608e40158013048600bc286800f274a371a017c7eb0f1a5054655401380122d340178013040a00aa009c02b0a1a4b24015801307520f3401f8193083d00fe0078dcf007e0edc62e8c3504ba316a01fc00f1b9e00fc0218c5d18b631442fb869b0819010e78f8dcf145236dc0978dc8807f140c015402f8056004c00486e3169a26ec33d9526805b0284015cdcf00524f8400893e1005a00ac17080aa805700ac011802d005e00fc14f93e1010600a468d800123022f7201fc02b01623282016c001002600fc1d48cab17924f84052881d01061e6c3c3802d002500fe58e802916564f84041857d014a209c3d9942d01d6222c40d928f1eea079c0158647006a0bb4017862b01a100be01793e1014a209c3d9881b251e208c3f4881d0f361e1c04183750d2200ac3238029002606b468e8cc516d215f4a1680351eea079c18983150942000401f8bd105765052017c00d002600ac01792351f460022017c02f03f100fe1d893b50736198c1a8834f033a1d3c9b387d901c2042c31880650ba500be00983a927c2029440e879b0f0e020c016c029020e0cda015cf1f1b924f840568dcf0052004430580a48053004c1d18009129203c200ac8270f6620743cd947b285a02749da40139b02151c55e400d8056003436486cf0cba004c015801508d24a8c3458689018a3dda009c02d0056005434586d10d921a24367868d030603b428d84f7254624747d48cbd0052004c0ef8272805b005401680850056003436786c90cba005407c868b0cda19a43448f77123a399c2ee402d8056003436786c90cba005434586d10d123ddc7688471197a00a407780e902d63bfa015c009002a11c4254801501f213243458689097a003c7bb84151ed602b41304015802a00ac25e8008805739a43458415001e3dac22e8f7680531a242c580290302147200ac015001a0a62014c68901fa) (ReplayFast.packedGroup 6 0xaa4096810f001a001c159400b807a00440098019001600c401780010b1600a40128675003600b4011897f2752015c15b402d8b7e16ec78e86d32955008e0098031005a492c92280792051006e0098011005215fc0188043007e006c011802c8053004c8ff40238c76010447d401b802200c4009888d2266491492484e7049e36ec51d880d1481006601a8031002624dc00d8011005e00a42278649003203dc0e1828d0516008407680010b160b0c0118737006601ec01d91c72142460c90682bf13d100d60108031002603b400880010afe162c65e80f90586021c73083a90032006c4c88045006a0ad40484045802200c4898948d230648fc025923a8017002c05a4005a5ce0012021d049000900fe38e8004807b3a74002403b80161dda01cc00b10e900d600588a28067002c49340318a220012017c6e3000900ae3538004804f002c68140258d7e0012011c3a903be014c05782d2801f06b4007402180160f1200bc0a90009003e0028511001e004e2868004801f0054009800f13a6002c00a803b1b460d7a007c00b00021a6c01d8b8b13ea0edc0a881fb008a3bdc2ae855f0f5e1eac3a187930ab24a3c0ba837d06f201548c8800f069a0bdc072401581420012009c547001235fc008c5030009002e00480050a220082003c07900e20092002c00b00ea004402380110746001c32380090dd608440028399127a084c1888329002a0eb43e48f7d00b60e440c780070c9e202c3cd94bd0055001e0088083000e01fca788074802301d40178001007e008c04280130c36018c00b804300560184018806907520024008804f0a0201dc34d80888047018c00b8013008600ac0188069068e0ea4309805d0622049c089401780c6004c005802b07620d1c08f803e8027020c031800100ea010c00b80130061005e03080090a7e00f402c4013805e00ac15c8023010a090c03691848023165432586071016123ca04400b8002010a002c0050042156c03a40058042001419480750ec202341e54005804201cc02480050d56008419d8027002200d40a585010016004c05c84fe80230cbc19d8001002e0944018803f002a00440428595006500d60008021008600e40108035002e1a741a292d90f0a1e3c04b837c807300840174027804200047578026800b012400b805f041a43e4002803880bf00844c48074804f02540498065004e22da024c021000201f4197833b002e00fc035859900620044019c309005500b60a48a2a8043140c0108eaf0ab61d8401c944e804b468c7f391348043140c2868ed70002005c0a1801fa1f2007c8788bef21e601e47e280f901bd007e033805e802f005c0008049003e08540378ed7011639ec028802d0042001c3168f1113ea223c012803301c500b600b8001003e0854037808b00a22764016804d87760132016c0170002007c10a806f1dae39ec02485f3005a276413986990116014410b86db106e1c1c326831120ce09ac9fb401f8002005c0408511009a005c00080810a22022c02886eb186e223c4ec8ed7003d022e00b80010a223ab42818038803f39ec00f94188103005c03a40498002005c286850f00dd011604781aa806702ec0a4808b02522ab200bc12118fa2524108857f01e60f5401985010a06088c9b886ef002e0e8c0ec8081008a13bc0244033824231f410880f312923abc0d683cd0af6088c9b88033013200e42ad815d02d2144400a91a9040e40ca04cc12118fa0844079894926e2006478e82230746076466480811dae0ada046c6eb018e3abc2ad848d0ada00e2039c21100e900a628d83590d7d00460088028801f01cc007407180e2003a03cc45b001d019e22b800e80ab10ac007404f8bee003a022c51f25f9004e26d8012807b1b0400940078002001a014c079007e2f4c027802905ba011401e808d00fa01549a287ed106e39ac1d6811d00e900f6027803f005200245e98067011a01541288085007a025e5118074811b04cc1d88661023d022e205800e8017002c95c40858016378a041c00b1be9020600580c880ff002c519407d801637aa03cc00b17d501b6005806c80ef002c6e040758016491a037c00b14ed01ae0058a8680d3002ca344067801622f2032c00b10fd018e0058d1080c3002c6c6405580162eba027c00b174101160058b928087002c5ea403f801637c201ac00b189900c60058b58805f002c6fc402b801632da014c00b17e100962f6800e802b002c19d80248023002c5f8802b17a50036a0980128017002c182800c8017002c6f2802f001a0054005803b00520ea465788b5006202940084031903a209c0eb87b3054100be004800d001625244b7400d80120034000802f0062029440e878705b65122018c02f002a003408894ef189d00be018803b001a008400a80ad265620743c38035022208f4a0a802f11da0942017c0ad265620743c38015001a044411e9415005d00d60068021008218ec056925e8063003401083cd0022003403483cd0022010401a8cb5015a382a006c00b006206fc005896f014a209c3d9881b251e20743cd87870106002c0188d09002a3794000800d023100c60058de516a200546578347001200c404180a522fe20746ef879b2a6652440db83ad0ec22b02018c02913120022014c00b12dd00560ca800117ae00240008029060a2bd400a8bd317a2))) (q (ReplayFast.packedGroup 3 0x1c0a18917043e203c2b14019800600340058007002200c40098001226a44c4059880f0ac6245a001c0310002001c00680511cf62764005801100260074001801b0032172c89d401b800e00c4009801b2269007607680010e520a24145809105b2223a00dc0ed2476428c4078563234605ac0dd89dc803339ec05980550b9a05ac43c8026801b0004018800702860044009801e80170004003803102860044009801f13b2013402840078042002c01e80310026004400c8007001a007c2c581ad0af600e481391310812467a006c0310002004c7f040078032002c2c5857f0026004401e8bef035a15ec000897f003a) (q (ReplayFast.packedGroup 1 0x5c0b28001801200f4008801323fe00c40008007001a27640058011002615ec0018019003602cc815923b006e203c2b191a3001e3f9a00dc0010062) (ReplayFast.packedGroup 0 0x2a005c0018001000a00ac0b240038006040400884c48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39031 : (runProg 6 (evenMask 217) (s39031,get4 s39031 0) p39031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h84 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39031 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z6791 u116 116),(R u1 Z5 1)⟩,⟨Z779,(R (R Z4803 u42 42) u106 106),(R Z7630 u116 116),Z779⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u20 20),(R Z5795 u127 127),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4200 u93 93),Z6940,(R u84 Z183 84)⟩,⟨(R u84 Z952 84),(R Z4955 u102 102),Z7841,(R u84 Z952 84)⟩,⟨Z1897,(R Z5512 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6036,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4412 u93 93),Z7152,Z387⟩,⟨(R u71 Z1165 71),(R Z5208 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2273 108),(R Z5601 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3327,(R (R Z6312 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z579 108),Z4603,Z7377,(R u108 Z579 108)⟩,⟨(R Z1366 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2486 108),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3548,Z6576,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z6826,(R u65 Z26 65)⟩,⟨(R Z809 u79 79),(R Z4850 u102 102),Z7659,(R Z809 u79 79)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨Z2831,Z5840,Z2831,Z2831⟩⟩,⟨⟨Z265,Z4266,(R (R Z6992 u28 28) u92 92),Z265⟩,⟨Z1034,(R Z4991 u102 102),Z1034,Z1034⟩,⟨(R u7 Z1997 7),(R (R Z5534 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6096 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4453 u117 117),(R (R Z7217 u28 28) u92 92),Z440⟩,⟨(R Z1207 u20 20),(R Z5230 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2297 46),Z5638,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,(R Z6394 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4660 u117 117),(R (R Z7445 u28 28) u92 92),Z625⟩,⟨(R u126 Z1541 126),(R Z5338 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R (R Z5734 u102 102) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z6668 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,Z6860,(R u1 Z42 1)⟩,⟨Z873,Z4873,(R (R (R Z7739 u28 28) u92 92) u116 116),Z873⟩,⟨Z1799,(R (R Z5465 u42 42) u106 106),Z1799,Z1799⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5861 u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4312 u127 127),Z7037,(R u7 Z312 7)⟩,⟨Z1088,(R (R Z5015 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u104 Z2075 104),(R Z5560 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6164 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4514 u42 42) u102 102) u106 106),(R Z7263 u116 116),(R Z488 u106 106)⟩,⟨Z1232,(R Z5257 u127 127),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,(R (R Z6454 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z670 46),(R Z4707 u127 127),(R (R Z7512 u28 28) u92 92),(R u46 Z670 46)⟩,⟨Z1584,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1584,Z1584⟩,⟨Z2611,(R (R Z5759 u42 42) u106 106),Z2611,Z2611⟩,⟨Z3647,Z6733,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,Z6902,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4903 u127 127),Z7769,(R u84 Z906 84)⟩,⟨(R u108 Z1846 108),Z5488,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2941 57),Z5972,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,Z7076,(R u7 Z335 7)⟩,⟨Z1127,Z5044,Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3301 126),Z6236,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4564 u42 42) u106 106),Z7323,(R Z541 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5281 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2423,Z5693,Z2423,Z2423⟩,⟨Z3498,Z6524,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R Z4750 u127 127),(R (R Z7578 u28 28) u92 92),(R u7 Z707 7)⟩,⟨Z1656,Z5406,Z1656,Z1656⟩,⟨(R Z2662 u116 116),(R (R Z5776 u42 42) u106 106),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z6761,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,Z6806,(R u1 Z13 1)⟩,⟨Z795,(R Z4824 u93 93),Z7637,Z795⟩,⟨Z1713,(R Z5429 u93 93),Z1713,Z1713⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5815 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4217,Z6952,Z194⟩,⟨(R u84 Z999 84),(R Z4967 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6052,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u93 93) u127 127),(R Z7170 u116 116),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5213,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2277 108),(R (R Z5611 u42 42) u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3337,Z6328,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z587 108),Z4628,Z7387,(R u108 Z587 108)⟩,⟨(R Z1388 u92 92),Z5315,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3566,Z6598,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z6840 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4860 u42 42) u106 106),(R (R Z7690 u28 28) u92 92),(R u1 Z823 1)⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2838,(R Z5846 u127 127),Z2838,Z2838⟩⟩,⟨⟨Z270,(R (R Z4275 u42 42) u106 106),(R (R (R Z6999 u28 28) u92 92) u116 116),Z270⟩,⟨Z1046,Z4996,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3048 121),Z6112,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,Z4464,Z7232,Z452⟩,⟨(R u84 Z1213 84),(R (R Z5237 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2304 46),(R Z5642 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,(R (R Z6410 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),Z4682,(R (R Z7452 u28 28) u92 92),(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),Z5346,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),(R Z5740 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R Z6710 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u93 93),Z6868,(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z4882 u127 127),(R (R Z7745 u28 28) u92 92),(R Z885 u20 20)⟩,⟨Z1808,(R (R (R Z5469 u42 42) u106 106) u117 117),Z1808,Z1808⟩,⟨Z2885,(R (R Z5865 u117 117) u127 127),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z317 7),Z4320,(R Z7051 u116 116),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5019 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5564 u93 93),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u126 Z3200 126),Z6180,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4524 u102 102),(R Z7281 u116 116),(R Z492 u106 106)⟩,⟨(R u57 Z1245 57),(R Z5262 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5666 u42 42) u106 106),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3443,Z6464,Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4716 u117 117),(R (R Z7525 u28 28) u92 92),Z683⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5374 u42 42) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2620,(R (R (R Z5764 u42 42) u106 106) u117 117),Z2620,Z2620⟩,⟨Z3663,Z6742,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R Z6915 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4932,Z7779,Z915⟩,⟨(R u108 Z1853 108),Z5496,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2949 121),(R (R Z5990 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4372 u93 93),Z7101,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5050 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u44 44),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3305 126),Z6252,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z546,(R (R Z4570 u42 42) u106 106),Z7337,Z546⟩,⟨Z1331,(R Z5288 u117 117),Z1331,Z1331⟩,⟨Z2428,(R Z5697 u127 127),Z2428,Z2428⟩,⟨Z3505,(R (R Z6536 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4779,(R (R Z7590 u28 28) u92 92),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5412 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R (R Z5780 u42 42) u106 106),Z2667,Z2667⟩,⟨Z3780,Z6766,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z6811,(R u1 Z18 1)⟩,⟨Z800,(R Z4837 u127 127),(R (R Z7645 u28 28) u92 92),Z800⟩,⟨Z1741,(R (R Z5433 u42 42) u106 106),Z1741,Z1741⟩,⟨(R u126 Z2813 126),(R Z5824 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,Z6965,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4972 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1931,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R (R Z6064 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4431 u42 42) u106 106),Z7182,(R u65 Z421 65)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R u108 Z2287 108),(R (R Z5615 u42 42) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3352,Z6356,Z3352,Z3352⟩⟩,⟨⟨Z602,(R Z4634 u117 117),Z7405,Z602⟩,⟨(R Z1392 u92 92),Z5322,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2507,(R Z5717 u102 102),Z2507,Z2507⟩,⟨Z3574,Z6628,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R (R (R Z6846 u28 28) u92 92) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4865 u42 42) u106 106),Z7699,(R u65 Z847 65)⟩,⟨Z1787,(R Z5453 u127 127),Z1787,Z1787⟩,⟨Z2848,(R Z5853 u117 117),Z2848,Z2848⟩⟩,⟨⟨Z294,Z4289,Z7003,Z294⟩,⟨(R Z1072 u117 117),(R Z5006 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3069 u127 127),(R (R Z6130 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z467,(R (R Z4475 u42 42) u106 106),(R (R Z7248 u28 28) u92 92),Z467⟩,⟨(R u84 Z1220 84),Z5245,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R Z5647 u117 117),Z2336,Z2336⟩,⟨Z3413,Z6422,Z3413,Z3413⟩⟩,⟨⟨Z654,(R Z4692 u127 127),(R Z7472 u116 116),Z654⟩,⟨Z1557,(R Z5351 u127 127),Z1557,Z1557⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5745 u102 102),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3617,Z6715,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4012 u42 42) u106 106),(R Z6881 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z4891,(R (R Z7751 u28 28) u92 92),(R u84 Z894 84)⟩,⟨Z1816,Z5473,Z1816,Z1816⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5870 u117 117) u127 127),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4332 u42 42) u106 106),Z7059,(R u71 Z322 71)⟩,⟨Z1116,(R Z5032 u117 117),Z1116,Z1116⟩,⟨Z2083,(R (R Z5568 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z6194 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z503,(R Z4546 u102 102),(R (R Z7297 u28 28) u92 92),Z503⟩,⟨(R u57 Z1254 57),(R (R Z5271 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,(R (R Z5670 u42 42) u106 106),Z2404,Z2404⟩,⟨Z3469,(R Z6486 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z690,(R Z4728 u127 127),Z7540,Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5378 u42 42) u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R (R Z5768 u42 42) u106 106),Z2635,Z2635⟩,⟨Z3706,Z6748,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4082 u42 42) u106 106),Z6923,Z156⟩,⟨(R Z938 u20 20),Z4940,Z7786,(R Z938 u20 20)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5502 u127 127),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2953 121),Z6002,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4388 u93 93),(R (R Z7129 u28 28) u92 92),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5193,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2220 108),(R (R Z5588 u42 42) u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,Z6268,Z3318,Z3318⟩⟩,⟨⟨Z557,(R (R Z4579 u42 42) u106 106),(R (R Z7356 u28 28) u92 92),Z557⟩,⟨Z1339,(R Z5299 u117 117),Z1339,Z1339⟩,⟨(R Z2449 u79 79),(R Z5701 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3521,(R (R Z6546 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4783 u127 127),(R (R Z7596 u28 28) u92 92),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z5417 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2672,(R (R (R Z5784 u42 42) u106 106) u117 117),Z2672,Z2672⟩,⟨Z3789,Z6771,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R (R Z6819 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R Z805 u79 79),Z4843,(R (R Z7651 u28 28) u92 92),(R Z805 u79 79)⟩,⟨(R Z1761 u102 102),Z5437,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2826,(R Z5832 u117 117),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4246,(R Z6980 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4983,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5529 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z6076,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4444,(R Z7200 u116 116),(R u65 Z428 65)⟩,⟨Z1198,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1198,Z1198⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5624 u127 127),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3359,Z6368,Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z4646 u127 127),(R (R Z7424 u28 28) u92 92),Z618⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5330 u42 42) u93 93) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z5728 u102 102) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z6648 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z6850,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4869,(R (R Z7733 u28 28) u92 92),(R u65 Z856 65)⟩,⟨Z1793,(R (R Z5460 u102 102) u117 117),Z1793,Z1793⟩,⟨Z2858,(R Z5857 u117 117),Z2858,Z2858⟩⟩,⟨⟨(R Z298 u102 102),Z4304,Z7024,(R Z298 u102 102)⟩,⟨Z1076,(R (R Z5011 u102 102) u127 127),Z1076,Z1076⟩,⟨(R u104 Z2062 104),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6144,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z478,Z4506,(R (R Z7254 u28 28) u92 92),Z478⟩,⟨(R u84 Z1225 84),Z5250,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),(R (R (R Z5653 u42 42) u102 102) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3424,(R Z6444 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u46 Z661 46),Z4700,(R (R Z7491 u28 28) u92 92),(R u46 Z661 46)⟩,⟨Z1563,Z5357,Z1563,Z1563⟩,⟨Z2596,(R (R Z5755 u42 42) u106 106),Z2596,Z2596⟩,⟨Z3633,Z6725,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,Z6892,(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z4897 u127 127),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u84 Z902 84)⟩,⟨Z1822,Z5483,Z1822,Z1822⟩,⟨(R u104 Z2920 104),Z5956,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z329 71),Z4350,Z7070,(R u71 Z329 71)⟩,⟨Z1123,(R Z5038 u117 117),Z1123,Z1123⟩,⟨(R Z2105 u42 42),(R (R Z5573 u93 93) u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6208,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4555 u42 42) u106 106),(R Z7305 u116 116),Z522⟩,⟨(R u121 Z1276 121),(R (R Z5275 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,Z5682,Z2413,Z2413⟩,⟨Z3488,(R (R Z6496 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z701 u110 110),(R Z4737 u93 93),(R (R Z7568 u28 28) u92 92),(R Z701 u110 110)⟩,⟨Z1642,Z5385,Z1642,Z1642⟩,⟨Z2658,(R (R Z5772 u42 42) u106 106),Z2658,Z2658⟩,⟨Z3742,Z6755,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,Z6934,(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4947,Z7822,(R u84 Z945 84)⟩,⟨Z1885,(R Z5508 u127 127),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6022 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4400 u93 93),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1149 7),Z5202,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2225 108),Z5592,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3322,Z6292,Z3322,Z3322⟩⟩,⟨⟨Z573,(R (R (R Z4586 u42 42) u106 106) u127 127),Z7364,Z573⟩,⟨(R Z1362 u28 28),(R Z5303 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5705,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3534,(R (R (R Z6564 u28 28) u92 92) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z764,(R Z4798 u127 127),Z7615,Z764⟩,⟨(R u65 Z1695 65),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,(R (R (R Z5788 u42 42) u106 106) u127 127),Z2680,Z2680⟩,⟨Z3800,Z6780,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,Z6792,(R u1 Z6 1)⟩,⟨Z780,(R Z4812 u127 127),Z7631,Z780⟩,⟨(R u65 Z1704 65),(R Z5426 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2692 u20 20),(R Z5807 u117 117),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z4204,Z6943,(R u84 Z184 84)⟩,⟨Z958,(R (R Z4956 u42 42) u106 106),(R Z7842 u116 116),Z958⟩,⟨Z1908,(R Z5513 u93 93),Z1908,Z1908⟩,⟨(R u121 Z2962 121),Z6040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4414 u93 93),(R Z7156 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2274 108),(R (R Z5608 u42 42) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3328,Z6316,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z581 108),Z4614,Z7382,(R u108 Z581 108)⟩,⟨Z1379,(R Z5311 u127 127),Z1379,Z1379⟩,⟨(R u108 Z2487 108),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3550,Z6580,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z6828,(R u65 Z27 65)⟩,⟨Z811,(R Z4853 u102 102),(R Z7671 u116 116),Z811⟩,⟨Z1766,(R Z5442 u127 127),Z1766,Z1766⟩,⟨Z2833,Z5841,Z2833,Z2833⟩⟩,⟨⟨Z267,Z4268,(R (R Z6994 u28 28) u92 92),Z267⟩,⟨Z1038,(R (R Z4992 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5535 u93 93) u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),Z6100,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z441,(R Z4456 u117 117),Z7221,Z441⟩,⟨(R u84 Z1209 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2299 46),(R Z5639 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,Z6400,Z3382,Z3382⟩⟩,⟨⟨Z632,Z4664,(R (R Z7446 u28 28) u92 92),Z632⟩,⟨(R u126 Z1542 126),(R (R Z5339 u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),(R Z5736 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,Z6672,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R Z6861 u116 116),(R u1 Z43 1)⟩,⟨Z882,(R Z4875 u127 127),(R (R Z7740 u28 28) u92 92),Z882⟩,⟨Z1802,(R (R Z5466 u42 42) u106 106),Z1802,Z1802⟩,⟨(R Z2876 u127 127),(R Z5862 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4313 u93 93),Z7040,(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5016 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2076 104),(R Z5561 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3195 126),Z6168,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z489 u106 106),(R (R (R Z4515 u42 42) u102 102) u106 106),Z7272,(R Z489 u106 106)⟩,⟨Z1235,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5663 u42 42) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3434,(R (R Z6456 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z679,(R Z4708 u127 127),Z7513,Z679⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5366 u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2612 u116 116),(R (R Z5761 u42 42) u106 106),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3649,Z6735,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u127 127),(R (R Z6907 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z4926 u102 102),Z7770,Z908⟩,⟨Z1848,(R Z5490 u117 117),Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z5980,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4364,(R Z7080 u116 116),(R u7 Z336 7)⟩,⟨Z1128,(R Z5046 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R Z5578 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z6240,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z543,(R (R Z4565 u42 42) u106 106),Z7326,Z543⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5284 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2425,(R Z5694 u117 117),Z2425,Z2425⟩,⟨Z3500,(R Z6528 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4774 u42 42) u106 106),Z7582,(R u7 Z710 7)⟩,⟨(R Z1657 u92 92),(R Z5407 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2663 u116 116),(R (R Z5777 u42 42) u106 106),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,(R Z6762 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z6808 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z796,(R (R Z4825 u93 93) u127 127),(R Z7641 u116 116),Z796⟩,⟨Z1724,(R (R Z5430 u93 93) u127 127),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5819 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4221,Z6953,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5519 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6056,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4422,(R Z7172 u116 116),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z5216,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2278 108),(R (R Z5612 u42 42) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3339,Z6340,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z590 108),Z4630,Z7396,(R u108 Z590 108)⟩,⟨(R Z1389 u92 92),(R (R Z5317 u42 42) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3568,Z6600,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R (R Z6841 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4862 u42 42) u106 106),(R (R Z7691 u28 28) u92 92),(R u65 Z840 65)⟩,⟨Z1773,(R Z5450 u117 117),Z1773,Z1773⟩,⟨Z2839,(R Z5847 u117 117),Z2839,Z2839⟩⟩,⟨⟨Z271,(R (R Z4276 u42 42) u106 106),(R (R Z7000 u28 28) u92 92),Z271⟩,⟨Z1047,Z4999,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z6120,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z454,(R Z4468 u127 127),Z7235,Z454⟩,⟨(R u84 Z1215 84),Z5239,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2308,(R Z5643 u117 117),Z2308,Z2308⟩,⟨Z3388,(R (R Z6412 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4684,Z7455,(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1547 u93 93),Z5347,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2560,(R Z5741 u102 102),Z2560,Z2560⟩,⟨Z3614,(R Z6712 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4008 u102 102),Z6871,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4888 u127 127),(R (R (R Z7746 u28 28) u92 92) u116 116),(R Z887 u20 20)⟩,⟨Z1813,(R (R Z5470 u42 42) u106 106),Z1813,Z1813⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z5866,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,Z7055,(R u71 Z318 71)⟩,⟨Z1108,(R (R (R Z5020 u42 42) u106 106) u127 127),Z1108,Z1108⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5565 u93 93) u127 127),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u126 Z3201 126),Z6184,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4532 u102 102),(R Z7290 u116 116),Z493⟩,⟨(R u57 Z1248 57),(R (R Z5268 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R (R Z5667 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3445,Z6468,Z3445,Z3445⟩⟩,⟨⟨Z684,(R (R Z4720 u117 117) u127 127),(R (R (R Z7529 u28 28) u92 92) u116 116),Z684⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5375 u42 42) u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2623,(R (R Z5765 u42 42) u106 106),Z2623,Z2623⟩,⟨Z3665,Z6745,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,Z6919,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4935,(R Z7780 u116 116),Z917⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5497,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z2950 121),(R (R Z5992 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4383 u42 42) u93 93) u106 106),(R (R Z7108 u28 28) u92 92),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5051 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2212 u44 44),(R (R Z5585 u93 93) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),(R (R Z6256 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R (R Z4571 u42 42) u106 106),Z7342,Z547⟩,⟨(R Z1336 u92 92),Z5292,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2429,(R Z5698 u117 117),Z2429,Z2429⟩,⟨Z3506,(R (R Z6538 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4780 u117 117),(R (R Z7591 u28 28) u92 92),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5413 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R (R Z5781 u42 42) u106 106),Z2668,Z2668⟩,⟨Z3783,Z6767,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z6812,(R u65 Z19 65)⟩,⟨Z801,(R Z4838 u102 102),(R (R Z7646 u28 28) u92 92),Z801⟩,⟨Z1754,Z5434,Z1754,Z1754⟩,⟨(R u126 Z2816 126),(R Z5828 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4239 u117 117),(R (R Z6972 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4975 u93 93) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1933 46),(R Z5525 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3020 57),Z6068,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4432 u42 42) u106 106),(R (R Z7192 u28 28) u92 92),(R u65 Z422 65)⟩,⟨Z1184,(R Z5221 u127 127),Z1184,Z1184⟩,⟨(R u108 Z2288 108),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3353,Z6360,Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4636 u117 117),(R (R Z7413 u28 28) u92 92),Z609⟩,⟨Z1393,Z5325,Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R Z5720 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6632,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R (R Z6847 u28 28) u92 92),Z35⟩,⟨(R u65 Z849 65),(R (R Z4866 u42 42) u106 106),Z7702,(R u65 Z849 65)⟩,⟨Z1788,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1788,Z1788⟩,⟨Z2850,Z5854,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u102 102),Z4291,Z7010,(R Z295 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5007 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R (R Z6132 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z469,Z4490,(R (R Z7249 u28 28) u92 92),Z469⟩,⟨(R u84 Z1221 84),(R Z5246 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u110 110),(R (R Z5649 u117 117) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3415,Z6424,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z656 46),(R Z4696 u117 117),Z7476,(R u46 Z656 46)⟩,⟨Z1558,(R Z5352 u102 102),Z1558,Z1558⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5747 u102 102) u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,Z6716,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,Z6882,(R u65 Z67 65)⟩,⟨Z897,Z4892,(R (R (R Z7752 u28 28) u92 92) u116 116),Z897⟩,⟨Z1817,Z5476,Z1817,Z1817⟩,⟨(R u104 Z2907 104),(R (R Z5871 u117 117) u127 127),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,Z7061,(R u71 Z325 71)⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z5569 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R (R Z6196 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,(R Z4548 u102 102),Z7298,Z514⟩,⟨(R u121 Z1265 121),(R (R Z5272 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2407,(R (R (R Z5671 u42 42) u106 106) u127 127),Z2407,Z2407⟩,⟨Z3470,(R Z6488 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z4730 u127 127),Z7546,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5379 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,(R (R Z5769 u42 42) u106 106),Z2637,Z2637⟩,⟨Z3716,Z6751,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4083 u42 42) u106 106),Z6925,Z159⟩,⟨(R Z940 u20 20),(R Z4941 u102 102),Z7795,(R Z940 u20 20)⟩,⟨Z1871,(R Z5503 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6004,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4390 u93 93),(R (R Z7130 u28 28) u92 92),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1145 7),Z5196,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2221 108),Z5589,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,Z6272,Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4582 u42 42) u106 106),(R (R Z7359 u28 28) u92 92),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1340 u92 92),Z5300,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5702 u117 117),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3522,(R (R Z6548 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R Z4785 u93 93),Z7599,(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5418 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),Z2674,Z2674⟩,⟨Z3793,Z6772,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z6820,(R u65 Z23 65)⟩,⟨(R Z806 u79 79),(R Z4845 u117 117),Z7653,(R Z806 u79 79)⟩,⟨(R Z1762 u106 106),Z5438,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2827,(R (R Z5834 u117 117) u127 127),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4248,(R (R Z6982 u28 28) u92 92),Z247⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5530 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z6080,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4448,(R (R Z7205 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R Z5226 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z5626,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3372,Z6370,Z3372,Z3372⟩⟩,⟨⟨Z620,(R Z4648 u127 127),Z7428,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5331 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z5730 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z6650,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z6854 u116 116),(R u1 Z39 1)⟩,⟨Z859,Z4870,(R (R Z7734 u28 28) u92 92),Z859⟩,⟨Z1794,(R Z5462 u102 102),Z1794,Z1794⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5858 u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4306,(R Z7025 u116 116),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5012 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u104 Z2064 104),(R Z5554 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6148,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4508,(R (R (R Z7255 u28 28) u92 92) u116 116),Z480⟩,⟨(R u84 Z1226 84),Z5253,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2347,(R Z5655 u102 102),Z2347,Z2347⟩,⟨Z3425,Z6446,Z3425,Z3425⟩⟩,⟨⟨Z663,Z4702,(R (R Z7502 u28 28) u92 92),Z663⟩,⟨Z1566,Z5360,Z1566,Z1566⟩,⟨(R Z2607 u116 116),(R (R Z5756 u42 42) u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3642,(R Z6729 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4036 u117 117),Z6894,(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R Z4899 u117 117),(R (R Z7758 u28 28) u92 92),(R u84 Z903 84)⟩,⟨Z1828,(R Z5484 u117 117),Z1828,Z1828⟩,⟨(R u104 Z2924 104),Z5960,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z332 71),Z4352,(R (R Z7072 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨(R u121 Z2121 121),(R Z5574 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6212,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4556 u42 42) u106 106),(R (R Z7310 u28 28) u92 92),Z529⟩,⟨(R u121 Z1277 121),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2417,Z5684,Z2417,Z2417⟩,⟨Z3489,Z6500,Z3489,Z3489⟩⟩,⟨⟨(R Z702 u110 110),Z4738,Z7571,(R Z702 u110 110)⟩,⟨(R Z1653 u92 92),(R Z5389 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2659,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2659,Z2659⟩,⟨Z3754,Z6756,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4108 u117 117),(R (R Z6936 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R u84 Z947 84),Z4949,(R Z7830 u116 116),(R u84 Z947 84)⟩,⟨Z1888,(R Z5509 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z6024 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4404 u93 93),(R (R Z7136 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5203,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2230,(R Z5597 u127 127),Z2230,Z2230⟩,⟨Z3323,Z6304,Z3323,Z3323⟩⟩,⟨⟨Z574,(R (R (R Z4587 u42 42) u106 106) u127 127),Z7367,Z574⟩,⟨(R Z1363 u28 28),Z5304,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z5706 u127 127),Z2454,Z2454⟩,⟨Z3545,(R (R Z6566 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z770,(R Z4799 u93 93),Z7620,Z770⟩,⟨(R u65 Z1698 65),(R Z5422 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,Z5791,Z2683,Z2683⟩,⟨Z3801,(R (R Z6783 u28 28) u92 92),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R (R Z6796 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z783,(R Z4813 u93 93),(R (R Z7633 u28 28) u92 92),Z783⟩,⟨Z1706,(R (R Z5427 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2735,(R Z5810 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4215 u42 42) u106 106),(R (R Z6949 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z969,(R Z4962 u117 117),(R Z7852 u116 116),Z969⟩,⟨(R Z1919 u102 102),(R Z5515 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2963 121),Z6044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4416 u93 93),(R Z7161 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2275 108),(R (R Z5609 u42 42) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3333,Z6318,Z3333,Z3333⟩⟩,⟨⟨Z583,Z4616,Z7385,Z583⟩,⟨Z1384,(R Z5313 u93 93),Z1384,Z1384⟩,⟨(R u104 Z2488 104),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3563,Z6592,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z6830,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4854 u102 102),Z7672,(R u1 Z814 1)⟩,⟨Z1768,(R (R Z5444 u42 42) u106 106),Z1768,Z1768⟩,⟨Z2834,(R Z5842 u127 127),Z2834,Z2834⟩⟩,⟨⟨Z268,(R (R Z4273 u42 42) u106 106),(R (R Z6995 u28 28) u92 92),Z268⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5537 u93 93) u102 102),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z6104,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z443,Z4457,(R (R Z7228 u28 28) u92 92),Z443⟩,⟨Z1210,(R Z5232 u93 93),Z1210,Z1210⟩,⟨(R u46 Z2300 46),Z5640,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3384,Z6404,Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4672 u127 127),(R (R Z7447 u28 28) u92 92),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1544 126),Z5340,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z6704 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,Z6863,(R u1 Z44 1)⟩,⟨Z883,Z4876,(R (R Z7741 u28 28) u92 92),Z883⟩,⟨Z1803,(R (R Z5467 u42 42) u106 106),Z1803,Z1803⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5863 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4314 u93 93),(R (R Z7043 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5017 u42 42) u106 106) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u126 Z3197 126),Z6172,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4516 u42 42) u102 102) u106 106),Z7275,(R Z490 u106 106)⟩,⟨(R u57 Z1239 57),(R Z5260 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5664 u42 42) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z6460,Z3437,Z3437⟩⟩,⟨⟨Z680,(R Z4709 u117 117),(R Z7520 u116 116),Z680⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5372 u102 102) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2613,(R (R Z5762 u42 42) u106 106),Z2613,Z2613⟩,⟨Z3651,(R (R Z6738 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4048 u127 127),Z6910,(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R Z4927 u42 42) u106 106),(R Z7774 u116 116),Z909⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5491,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2947 57),Z5984,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4366 u127 127),Z7088,(R u7 Z337 7)⟩,⟨Z1129,(R Z5047 u117 117),Z1129,Z1129⟩,⟨Z2189,(R (R Z5580 u93 93) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z6244,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4567 u42 42) u106 106),(R (R Z7333 u28 28) u92 92),(R Z544 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5285,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2426,Z5695,Z2426,Z2426⟩,⟨Z3501,Z6532,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4775,(R (R Z7588 u28 28) u92 92),(R u7 Z713 7)⟩,⟨(R Z1658 u92 92),(R Z5408 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2664 u116 116),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z6763,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,Z6809,(R u1 Z16 1)⟩,⟨Z797,(R (R Z4828 u42 42) u106 106),(R (R Z7643 u28 28) u92 92),Z797⟩,⟨(R Z1734 u42 42),Z5431,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5821,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4224,(R Z6957 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u117 117),(R (R Z5520 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6060,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4424,Z7173,(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5217,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2285 108),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3341,Z6348,Z3341,Z3341⟩⟩,⟨⟨(R Z593 u92 92),Z4632,(R (R Z7401 u28 28) u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),Z5318,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2499 108),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3570,Z6602,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R Z6842 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4863 u42 42) u106 106),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u65 Z843 65)⟩,⟨Z1777,Z5451,Z1777,Z1777⟩,⟨Z2840,(R (R Z5849 u117 117) u127 127),Z2840,Z2840⟩⟩,⟨⟨Z287,Z4280,Z7001,Z287⟩,⟨Z1049,(R (R (R Z5002 u42 42) u102 102) u106 106),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6124,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z461,(R (R Z4473 u42 42) u106 106),(R (R Z7238 u28 28) u92 92),Z461⟩,⟨Z1217,Z5241,Z1217,Z1217⟩,⟨Z2310,Z5644,Z2310,Z2310⟩,⟨Z3390,Z6416,Z3390,Z3390⟩⟩,⟨⟨Z652,Z4686,Z7468,Z652⟩,⟨Z1553,(R Z5348 u117 117),Z1553,Z1553⟩,⟨Z2564,(R (R Z5742 u102 102) u127 127),Z2564,Z2564⟩,⟨Z3615,Z6713,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4010 u42 42) u106 106),(R Z6872 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4889,(R (R Z7747 u28 28) u92 92),(R u84 Z891 84)⟩,⟨Z1814,(R (R Z5471 u42 42) u106 106),Z1814,Z1814⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5868 u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4330 u42 42) u106 106),Z7056,(R u71 Z319 71)⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨(R u104 Z2081 104),(R Z5566 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 Z3203 126),Z6188,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z496,(R (R Z4540 u102 102) u117 117),Z7294,Z496⟩,⟨(R u57 Z1250 57),(R (R Z5269 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,(R (R (R Z5668 u42 42) u106 106) u117 117),Z2402,Z2402⟩,⟨Z3446,Z6472,Z3446,Z3446⟩⟩,⟨⟨Z686,Z4722,Z7532,Z686⟩,⟨Z1606,(R (R Z5376 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2632,(R (R Z5766 u42 42) u106 106),Z2632,Z2632⟩,⟨Z3670,(R Z6746 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4068 u93 93),Z6920,(R u71 (R u65 Z127 65) 71)⟩,⟨Z930,(R Z4938 u93 93),Z7781,Z930⟩,⟨(R u104 Z1857 104),(R Z5498 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2951 121),Z5996,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4384 u42 42) u93 93) u106 106),Z7112,(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5052 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2213 u44 44),(R (R Z5586 u93 93) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3315 u127 127),Z6260,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z548,(R (R (R Z4575 u42 42) u106 106) u117 117),Z7347,Z548⟩,⟨(R Z1337 u92 92),Z5295,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2432,Z5699,Z2432,Z2432⟩,⟨Z3517,(R (R Z6542 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),Z4781,(R (R Z7594 u28 28) u92 92),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2669,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2669,Z2669⟩,⟨Z3784,(R (R Z6769 u28 28) u92 92),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z6815,(R u65 Z20 65)⟩,⟨Z803,(R (R Z4839 u42 42) u106 106),(R (R Z7649 u28 28) u92 92),Z803⟩,⟨(R (R Z1759 u102 102) u106 106),Z5435,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2821 u102 102) u117 117),Z5829,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),Z6973,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4980 u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1977,(R Z5526 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6070,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4436,Z7195,(R u65 Z424 65)⟩,⟨Z1196,(R Z5222 u93 93),Z1196,Z1196⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5619,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3355,(R (R Z6362 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z611,Z4640,Z7416,Z611⟩,⟨Z1461,(R Z5327 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z5723 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3578,Z6644,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z6848,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4867 u42 42) u106 106) u127 127),(R Z7716 u116 116),(R u65 Z851 65)⟩,⟨Z1789,(R Z5456 u102 102),Z1789,Z1789⟩,⟨Z2851,Z5855,Z2851,Z2851⟩⟩,⟨⟨(R Z296 u102 102),Z4296,Z7016,(R Z296 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5008 u102 102) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6136,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z472,Z4494,(R (R Z7250 u28 28) u92 92),Z472⟩,⟨Z1223,(R Z5247 u102 102),Z1223,Z1223⟩,⟨(R Z2344 u110 110),(R Z5651 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3417,Z6428,Z3417,Z3417⟩⟩,⟨⟨Z657,Z4697,(R Z7477 u116 116),Z657⟩,⟨Z1559,(R (R Z5353 u42 42) u106 106),Z1559,Z1559⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5750 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,Z6722,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,Z6889,(R u65 Z68 65)⟩,⟨Z899,(R Z4893 u127 127),(R (R Z7753 u28 28) u92 92),Z899⟩,⟨Z1818,(R Z5477 u117 117),Z1818,Z1818⟩,⟨(R u104 Z2912 104),(R Z5872 u127 127),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z326 71),Z4340,Z7062,(R u71 Z326 71)⟩,⟨Z1119,(R Z5035 u127 127),Z1119,Z1119⟩,⟨(R u57 Z2097 57),(R (R Z5571 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6200,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z515,(R (R Z4553 u42 42) u106 106),Z7300,Z515⟩,⟨(R u121 Z1270 121),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,Z5674,Z2411,Z2411⟩,⟨Z3471,Z6492,Z3471,Z3471⟩⟩,⟨⟨Z695,(R Z4732 u127 127),(R Z7550 u116 116),Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5380 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R (R Z5770 u42 42) u106 106) u117 117),Z2655,Z2655⟩,⟨Z3719,Z6752,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4084 u42 42) u106 106),Z6926,(R Z162 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4942 u42 42) u106 106),(R Z7796 u116 116),(R Z942 u20 20)⟩,⟨Z1874,(R (R Z5505 u117 117) u127 127),Z1874,Z1874⟩,⟨(R u121 Z2955 121),Z6008,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4392 u93 93),(R (R Z7131 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5198 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2222 108),Z5590,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3320,Z6284,Z3320,Z3320⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4583 u42 42) u106 106),(R (R Z7361 u28 28) u92 92),(R (R Z571 u28 28) u44 44)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5703 u117 117),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3524,(R (R Z6560 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R Z4789 u42 42) u106 106),Z7602,Z758⟩,⟨(R u65 Z1692 65),(R Z5419 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R (R Z5786 u42 42) u106 106),Z2677,Z2677⟩,⟨Z3795,Z6773,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z6822,(R u65 Z24 65)⟩,⟨(R Z807 u79 79),(R Z4848 u127 127),Z7654,(R Z807 u79 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5439 u117 117),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2828,(R Z5836 u127 127),Z2828,Z2828⟩⟩,⟨⟨Z259,(R Z4252 u127 127),Z6983,Z259⟩,⟨Z1025,Z4989,Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z6092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4450,Z7209,(R u65 Z431 65)⟩,⟨(R Z1204 u20 20),(R Z5227 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5628 u117 117),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3373,Z6380,Z3373,Z3373⟩⟩,⟨⟨Z621,Z4652,Z7438,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5334 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R (R Z5731 u102 102) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,Z6652,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3966,Z6855,(R u1 Z40 1)⟩,⟨Z864,Z4871,(R (R Z7735 u28 28) u92 92),Z864⟩,⟨Z1796,(R (R Z5463 u102 102) u127 127),Z1796,Z1796⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5859 u117 117) u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4308,Z7026,(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5013 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u104 Z2073 104),(R (R Z5558 u93 93) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u108 Z3103 108),Z6160,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z483,(R Z4510 u127 127),(R (R Z7256 u28 28) u92 92),Z483⟩,⟨(R u84 Z1227 84),Z5255,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5656 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,Z6448,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z665 46),Z4704,Z7503,(R u46 Z665 46)⟩,⟨Z1574,Z5361,Z1574,Z1574⟩,⟨(R Z2608 u116 116),(R (R (R Z5757 u42 42) u106 106) u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3644,Z6731,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z4038,Z6895,Z87⟩,⟨(R u84 Z904 84),(R (R Z4900 u117 117) u127 127),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u84 Z904 84)⟩,⟨Z1834,Z5485,Z1834,Z1834⟩,⟨(R Z2926 u116 116),Z5964,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4356 u117 117),Z7073,(R (R u71 Z333 71) u79 79)⟩,⟨Z1125,(R Z5041 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2123 121),(R Z5575 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6224,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4560 u42 42) u106 106),Z7314,Z535⟩,⟨(R Z1282 u93 93),Z5279,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2418,(R Z5686 u127 127),Z2418,Z2418⟩,⟨Z3491,Z6508,Z3491,Z3491⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4741 u42 42) u106 106),Z7572,(R Z703 u110 110)⟩,⟨(R Z1654 u92 92),Z5391,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2660 u116 116),(R (R Z5774 u42 42) u106 106),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,Z6757,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4114,Z6937,(R Z166 u20 20)⟩,⟨(R u84 Z948 84),(R Z4951 u127 127),Z7831,(R u84 Z948 84)⟩,⟨Z1893,(R (R Z5510 u93 93) u102 102),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6028,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4406 u93 93) u117 117),Z7139,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1161 71),Z5206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,(R (R (R Z5598 u42 42) u102 102) u106 106),Z2233,Z2233⟩,⟨Z3325,Z6308,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4588 u42 42) u106 106) u127 127),Z7369,(R u108 Z576 108)⟩,⟨(R Z1364 u28 28),(R Z5306 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R Z5707 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3546,(R (R Z6568 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z775,Z4800,(R Z7621 u116 116),Z775⟩,⟨(R u65 Z1700 65),(R Z5423 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2688 u20 20),(R Z5792 u117 117),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3803,Z6786,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3824,Z6799,(R u1 Z10 1)⟩,⟨Z784,(R (R (R Z4816 u42 42) u93 93) u106 106),Z7634,Z784⟩,⟨Z1712,(R Z5428 u93 93),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5812 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R (R Z4216 u42 42) u106 106),Z6950,Z189⟩,⟨(R u84 Z997 84),(R Z4966 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5516 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2964 121),Z6048,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4418 u93 93) u127 127),Z7162,(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),(R (R Z5212 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2276 108),(R (R Z5610 u42 42) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3335,Z6324,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z585 108),Z4624,(R Z7386 u116 116),(R u108 Z585 108)⟩,⟨Z1386,Z5314,Z1386,Z1386⟩,⟨(R u104 Z2489 104),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3564,(R Z6596 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R (R Z6839 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4859 u42 42) u106 106),(R (R Z7688 u28 28) u92 92),(R u1 Z817 1)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨Z2836,Z5844,Z2836,Z2836⟩⟩,⟨⟨Z269,(R (R Z4274 u42 42) u106 106),(R (R Z6998 u28 28) u92 92),Z269⟩,⟨Z1044,Z4995,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3047 121),Z6108,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z446,Z4460,Z7229,Z446⟩,⟨Z1212,(R (R Z5234 u93 93) u127 127),Z1212,Z1212⟩,⟨(R u46 Z2302 46),Z5641,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3385,Z6408,Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4674,(R (R (R Z7451 u28 28) u92 92) u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R (R Z5342 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R Z5738 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z6708,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R Z6867 u116 116),(R u1 Z45 1)⟩,⟨Z884,Z4878,(R (R Z7742 u28 28) u92 92),Z884⟩,⟨Z1805,(R (R Z5468 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2878,(R Z5864 u117 117),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),(R Z4316 u93 93),Z7046,(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5018 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5563 u93 93),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3199 126),Z6176,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4520 u102 102),Z7280,(R Z491 u106 106)⟩,⟨(R u57 Z1242 57),(R Z5261 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5665 u42 42) u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,Z6462,Z3441,Z3441⟩⟩,⟨⟨Z681,(R Z4712 u117 117),(R (R Z7522 u28 28) u92 92),Z681⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5373 u42 42) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2619,(R (R Z5763 u42 42) u106 106),Z2619,Z2619⟩,⟨Z3661,Z6741,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,Z6911,(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z4929,Z7776,Z910⟩,⟨(R u104 Z1851 104),Z5494,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4368 u127 127),(R (R Z7097 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R (R Z5581 u93 93) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3304 126),Z6248,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4568 u42 42) u106 106),Z7334,(R Z545 u79 79)⟩,⟨Z1322,Z5287,Z1322,Z1322⟩,⟨Z2427,Z5696,Z2427,Z2427⟩,⟨Z3503,(R (R Z6534 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),Z4778,(R (R Z7589 u28 28) u92 92),(R u7 Z714 7)⟩,⟨Z1659,(R Z5411 u127 127),Z1659,Z1659⟩,⟨Z2665,(R (R (R Z5779 u42 42) u106 106) u117 117),Z2665,Z2665⟩,⟨Z3778,Z6764,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z6810,(R u1 Z17 1)⟩,⟨Z798,(R Z4834 u117 117),(R (R Z7644 u28 28) u92 92),Z798⟩,⟨(R Z1736 u42 42),(R Z5432 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2809 126),(R Z5822 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,(R (R Z6961 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4971 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u46 Z1929 46),(R (R Z5521 u93 93) u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3018,(R (R Z6062 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4430 u42 42) u106 106),Z7176,(R u65 Z418 65)⟩,⟨Z1177,(R Z5218 u117 117),Z1177,Z1177⟩,⟨(R u108 Z2286 108),(R (R Z5614 u42 42) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3351,Z6352,Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4633 u117 117),Z7404,Z599⟩,⟨(R Z1391 u92 92),Z5321,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u104 Z2500 104),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3572,(R Z6622 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z6845 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4864 u42 42) u106 106) u117 117),(R (R Z7696 u28 28) u92 92),(R u65 Z845 65)⟩,⟨Z1782,Z5452,Z1782,Z1782⟩,⟨Z2842,(R Z5851 u127 127),Z2842,Z2842⟩⟩,⟨⟨Z290,Z4284,Z7002,Z290⟩,⟨(R Z1070 u93 93),(R Z5003 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z6128,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4474 u42 42) u106 106),Z7242,(R Z462 u42 42)⟩,⟨(R u84 Z1219 84),(R Z5243 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z5646 u127 127),Z2334,Z2334⟩,⟨Z3412,Z6418,Z3412,Z3412⟩⟩,⟨⟨Z653,Z4688,Z7471,Z653⟩,⟨Z1554,Z5350,Z1554,Z1554⟩,⟨Z2576,(R Z5744 u102 102),Z2576,Z2576⟩,⟨Z3616,Z6714,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4011 u42 42) u106 106),Z6873,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z4890 u117 117),(R (R Z7748 u28 28) u92 92),(R u84 Z892 84)⟩,⟨Z1815,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1815,Z1815⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z5869 u117 117),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4331 u42 42) u106 106),(R (R Z7058 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1115,Z5031,Z1115,Z1115⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5567 u93 93),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u126 Z3204 126),Z6192,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,(R Z4544 u102 102),Z7295,Z499⟩,⟨(R u57 Z1253 57),(R (R Z5270 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2403,(R (R Z5669 u42 42) u106 106),Z2403,Z2403⟩,⟨Z3447,Z6484,Z3447,Z3447⟩⟩,⟨⟨Z689,Z4724,Z7533,Z689⟩,⟨Z1614,(R (R Z5377 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2634,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2634,Z2634⟩,⟨Z3703,Z6747,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4081 u42 42) u106 106),(R (R Z6922 u28 28) u92 92),Z141⟩,⟨Z935,Z4939,(R Z7785 u116 116),Z935⟩,⟨(R u108 Z1859 108),(R Z5499 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2952 121),Z5998,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4386 u93 93),(R (R Z7128 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2219 108),(R Z5587 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z6264,Z3317,Z3317⟩⟩,⟨⟨Z551,(R (R Z4577 u42 42) u106 106),(R (R Z7353 u28 28) u92 92),Z551⟩,⟨(R Z1338 u92 92),Z5298,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2438,Z5700,Z2438,Z2438⟩,⟨Z3519,(R (R Z6544 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4782,(R (R (R Z7595 u28 28) u92 92) u116 116),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R (R (R Z5783 u42 42) u106 106) u117 117),Z2671,Z2671⟩,⟨Z3787,Z6770,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z6817,(R u65 Z21 65)⟩,⟨Z804,Z4841,(R (R (R Z7650 u28 28) u92 92) u116 116),Z804⟩,⟨(R (R Z1760 u102 102) u106 106),Z5436,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2825,(R Z5831 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4244,Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z4981 u42 42) u106 106),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5527 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6074,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4440,Z7196,(R u65 Z427 65)⟩,⟨Z1197,(R Z5223 u93 93),Z1197,Z1197⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5621 u117 117),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3357,(R (R Z6364 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z615,Z4644,Z7417,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5328 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z5727 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,(R Z6646 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,Z6849,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4868,Z7731,(R u65 Z854 65)⟩,⟨Z1791,(R Z5459 u102 102),Z1791,Z1791⟩,⟨Z2857,(R Z5856 u127 127),Z2857,Z2857⟩⟩,⟨⟨(R Z297 u102 102),(R Z4300 u117 117),(R Z7020 u116 116),(R Z297 u102 102)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5010 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2061 104),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6138,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z477,Z4502,(R (R Z7251 u28 28) u92 92),Z477⟩,⟨Z1224,(R (R Z5248 u42 42) u106 106),Z1224,Z1224⟩,⟨(R Z2345 u110 110),(R Z5652 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,Z6440,Z3422,Z3422⟩⟩,⟨⟨(R u46 Z659 46),Z4698,(R Z7486 u116 116),(R u46 Z659 46)⟩,⟨Z1560,Z5356,Z1560,Z1560⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5753 u42 42) u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3632,Z6724,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R (R Z6891 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z4894 u117 117),(R (R Z7756 u28 28) u92 92),(R u84 Z901 84)⟩,⟨Z1821,(R Z5480 u127 127),Z1821,Z1821⟩,⟨(R u104 Z2914 104),Z5954,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4346,Z7069,(R u71 Z328 71)⟩,⟨Z1121,Z5036,Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R Z5572 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,Z6204,Z3231,Z3231⟩⟩,⟨⟨Z519,(R (R Z4554 u42 42) u106 106),Z7301,Z519⟩,⟨(R u121 Z1271 121),(R (R Z5274 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2412,Z5681,Z2412,Z2412⟩,⟨Z3472,(R (R Z6494 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z700 u110 110),Z4735,(R Z7564 u116 116),(R Z700 u110 110)⟩,⟨Z1640,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1640,Z1640⟩,⟨Z2657,(R (R Z5771 u42 42) u106 106),Z2657,Z2657⟩,⟨Z3722,(R (R Z6754 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z163,Z4088,Z6931,Z163⟩,⟨Z943,Z4945,(R Z7821 u116 116),Z943⟩,⟨Z1879,(R Z5507 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6020,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4396 u93 93),(R (R Z7134 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5199,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2224 108),Z5591,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3321,(R Z6288 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4584 u42 42) u106 106),Z7363,(R (R Z572 u28 28) u44 44)⟩,⟨Z1358,(R Z5302 u127 127),Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5704 u117 117) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3527,(R (R (R Z6562 u28 28) u92 92) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z759,Z4797,Z7612,Z759⟩,⟨(R u65 Z1694 65),(R (R Z5420 u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2678,Z2678⟩,⟨Z3799,Z6776,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z6823,(R u65 Z25 65)⟩,⟨(R Z808 u79 79),(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z7658 u116 116),(R Z808 u79 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5440,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2830,(R Z5839 u117 117),Z2830,Z2830⟩⟩,⟨⟨Z262,(R Z4260 u93 93),(R Z6990 u116 116),Z262⟩,⟨Z1032,(R Z4990 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z6094 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4452,(R Z7213 u116 116),Z436⟩,⟨(R Z1205 u20 20),(R Z5229 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,(R Z5631 u127 127),Z2295,Z2295⟩,⟨Z3375,Z6392,Z3375,Z3375⟩⟩,⟨⟨Z623,Z4656,(R (R Z7444 u28 28) u92 92),Z623⟩,⟨(R u126 Z1539 126),(R Z5335 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),(R Z5732 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z6664,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3974,Z6857,(R u1 Z41 1)⟩,⟨Z871,(R Z4872 u117 117),(R (R Z7738 u28 28) u92 92),Z871⟩,⟨Z1797,(R (R Z5464 u42 42) u106 106),Z1797,Z1797⟩,⟨(R Z2874 u117 117),Z5860,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4309 u127 127),(R Z7034 u116 116),(R u7 Z305 7)⟩,⟨Z1082,(R (R Z5014 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u104 Z2074 104),(R Z5559 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6162 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z487,(R Z4512 u127 127),Z7259,Z487⟩,⟨Z1228,Z5256,Z1228,Z1228⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5660 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3428,Z6452,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z667 46),(R Z4706 u127 127),(R Z7510 u116 116),(R u46 Z667 46)⟩,⟨Z1579,(R Z5362 u127 127),Z1579,Z1579⟩,⟨(R Z2610 u116 116),(R (R Z5758 u42 42) u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3645,Z6732,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,Z6901,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z4901,(R (R (R Z7768 u28 28) u92 92) u116 116),(R u84 Z905 84)⟩,⟨(R u104 Z1845 104),(R Z5487 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2939 57),Z5968,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4358,Z7075,Z334⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6232,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4562 u42 42) u106 106),(R (R Z7322 u28 28) u92 92),(R Z540 u79 79)⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨Z2420,Z5687,Z2420,Z2420⟩,⟨Z3493,Z6512,Z3493,Z3493⟩⟩,⟨⟨(R Z704 u110 110),Z4745,Z7577,(R Z704 u110 110)⟩,⟨(R Z1655 u92 92),Z5398,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2661 u116 116),(R (R (R Z5775 u42 42) u106 106) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3757,Z6758,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4116,Z6939,(R u84 Z181 84)⟩,⟨(R u84 Z950 84),Z4954,(R Z7840 u116 116),(R u84 Z950 84)⟩,⟨Z1895,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1895,Z1895⟩,⟨(R u121 Z2960 121),Z6032,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4408 u93 93) u117 117),(R Z7150 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5207 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,(R Z5600 u102 102),Z2241,Z2241⟩,⟨Z3326,(R (R Z6310 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z577,Z4602,Z7371,Z577⟩,⟨(R Z1365 u28 28),(R Z5307 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3547,Z6572,Z3547,Z3547⟩⟩,⟨⟨Z777,(R Z4802 u102 102),Z7622,Z777⟩,⟨(R u65 Z1701 65),(R Z5424 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u20 20),Z5794,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3805,Z6787,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39031 ok39031)
