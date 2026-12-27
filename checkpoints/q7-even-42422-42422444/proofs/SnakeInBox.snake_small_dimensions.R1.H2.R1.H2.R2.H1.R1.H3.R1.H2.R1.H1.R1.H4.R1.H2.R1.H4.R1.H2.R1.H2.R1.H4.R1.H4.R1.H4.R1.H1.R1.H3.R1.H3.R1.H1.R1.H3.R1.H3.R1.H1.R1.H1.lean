import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37380 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 6789194529629104635916) (lf 90117)) (node (lf 53330676293661) (lf 98964502642728) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 1108013067185963174) (lf 1130494775867523092) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 221195) (lf 102263909990407) (lf 6789095455934860443670) (lf 221195)) (node (lf 26940786663433) (lf 125352782102568) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1080989262411497536) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 1130514567882424352) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 792721498568998944) (lf 10134659219)) (node (lf 132503030833297) (lf 819754092523339828) (lf 132503030833297) (lf 132503030833297)) (node (lf 1540295950055694418) (lf 1117004866230616140) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2039929) (lf 16443277380) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 900805692213428252) (lf 8191210143922015158310) (lf 85232590957988797898440714)) (node (lf 9076653868811560468630) (lf 963870381587300406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 9150666050922397696102) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 7010510420318724866056) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3408215) (lf 127552744914956) (lf 1204359)) (node (lf 2885984291) (lf 1080966172666970152) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 9150666026733141884986) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227497) (lf 1103466581167652886) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112710479093893) (lf 136347495235595) (lf 1071939182068580374) (lf 112710479093893)) (node (lf 89464347826477860678565896) (lf 810742499382820908) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 647243) (lf 918844283602698312) (lf 647243) (lf 647243)) (node (lf 16175186096) (lf 1130525563267301412) (lf 16175186096) (lf 16175186096))) (node (node (lf 12147925139) (lf 1080990363735162982) (lf 8560172043696106668064) (lf 12147925139)) (node (lf 12282388627) (lf 1053941275965259828) (lf 12282388627) (lf 12282388627)) (node (lf 15101239497) (lf 981902374967394390) (lf 15101239497) (lf 15101239497)) (node (lf 8523735135) (lf 1103509466953613406) (lf 8523735135) (lf 8523735135))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 13556596778) (lf 1286173)) (node (lf 136351858475188) (lf 8855355989767643299894) (lf 136351858475188) (lf 136351858475188)) (node (lf 1859683) (lf 1130494775062216712) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 8191210127429340741640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 8560009907512451268628) (lf 2483134469)) (node (lf 99517413499043) (lf 954873077803057192) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1026932871938015296) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1130534358420930582) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 918836587893719098) (lf 6051252716781923729434) (lf 1695889)) (node (lf 1351106279510409228) (lf 1008900880973955116) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716463577138528272) (lf 8855464086054305038408) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023651) (lf 138000520839210) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291965446) (lf 1116978477548240924) (lf 6789194542823244169252) (lf 10256777044239291965446)) (node (lf 101716973625493) (lf 981883683269722164) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 1008926171754922074) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 6051198663690790535176) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 8855464061865049227292) (lf 104465953177656) (lf 103914654638221)) (node (lf 12685107381) (lf 8855446061760190873654) (lf 12685107381) (lf 12685107381)) (node (lf 57731139264581) (lf 1103463281961631756) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440941) (lf 82472767504396) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3391859) (lf 8781442893991406600212) (lf 73735)) (node (lf 56628540153895) (lf 116556688949288) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1035945568885194816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 137454927306954) (lf 1130531060154433562) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 270353) (lf 128652189450304) (lf 7010591495007622332442) (lf 270353)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 9150566957436944203852) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 6863008536317934354460) (lf 127554355527716) (lf 12416360585)) (node (lf 105015777091735) (lf 1116991672091082804) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 8855473106447699329120) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6051252706886319079432) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1053936877918584872) (lf 127556100358206) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 963872580610555962) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099005867796758692) (lf 16442818572) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3539277) (lf 8781442889593360089100) (lf 548871)) (node (lf 10625756967207516225552) (lf 954863182198259752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 8486484160886587736122) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 1130504671472320532) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 963856091224653852) (lf 6789122477532624715798) (lf 1269899)) (node (lf 57727112241161) (lf 126452293746728) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167947789) (lf 1080990361923141696) (lf 5167947789) (lf 5167947789)) (node (lf 131957436268774) (lf 1130531060557086752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10403111059) (lf 119856096591962) (lf 6789194540624220913696) (lf 10403111059)) (node (lf 16107577488) (lf 8855256909476329340980) (lf 16107577488) (lf 16107577488)) (node (lf 16577716439) (lf 9150593983432754987092) (lf 16577716439) (lf 16577716439)) (node (lf 16712130745) (lf 1103509465208782916) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 981870486714056732) (lf 122056931524646) (lf 120407194837147)) (node (lf 66524279136309) (lf 1035927976698970166) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008928926708973726) (lf 1117021358905032810) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162395) (lf 828737101985300488) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3391835) (lf 82473304375316) (lf 1335435)) (node (lf 15235063971) (lf 112155286831144) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 954873077803057216) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 1130493676490096662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7526974222789667537028) (lf 837764098019508268) (lf 8781442895090918227990) (lf 7526974222789667537028)) (node (lf 58827831894059) (lf 9150404810258172526636) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8043744296414825070664) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 134701314818086) (lf 974931) (lf 974931))) (node (node (lf 12147990677) (lf 128651921178730) (lf 130852622024736) (lf 12147990677)) (node (lf 1482805) (lf 8265042163909842763828) (lf 1482805) (lf 1482805)) (node (lf 1745097) (lf 8855446079352376918102) (lf 1745097) (lf 1745097)) (node (lf 14093884494345342271550) (lf 5460866824533992112136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888187405) (lf 954848891365916700) (lf 7231952435987167510576) (lf 18143888187405)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1103483072902791176) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 111059801817096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 7010501419716539875348) (lf 4630814725)) (node (lf 125906229502117) (lf 1080973869248479272) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028745) (lf 112158642372672) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 1103473178505953306) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695879) (lf 1008908577555300359) (lf 87971265249306) (lf 1695879)) (node (lf 103915460010125) (lf 1116987273641459756) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1035937873914544200) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 2056234) (lf 2056403) (lf 2056403))) (node (node (lf 12282224791) (lf 7527046286976412385308) (lf 7231952429390097743908) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 8855446060660679245876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 8855491117547673960538) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 8559955857719852957704) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 9150620974244193681436) (lf 107764488110136) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 1026920779055136822) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339044) (lf 1130488178260787212) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211569) (lf 693631311247785996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7231979442191768993812) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 117656200593448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 1053962166686400576) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574827) (lf 1103473178908606496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 9060728896) (lf 8560117997202043240474) (lf 11879456909)) (node (lf 1450033) (lf 8855464070661142249516) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8634085144969901506636) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 16443179064) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319049) (lf 7896026204447548293148) (lf 855775192826593318) (lf 1319049)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 9150639026026098540640) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 7010483398720960593928) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 98960341893160) (lf 122058944790596) (lf 10805829787)) (node (lf 12819316894) (lf 1035930175722225722) (lf 12819316894) (lf 12819316894)) (node (lf 108203214782563847118798886) (lf 1103503963892465676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 8781388846397831544844) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 7453313345080875483148) (lf 548899)) (node (lf 15100813471) (lf 1026920777309929512) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 981886981804605498) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 16442884116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 4295294983) (lf 6125057705276382412822) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 1117024657037197352) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849485) (lf 1117021358502264896) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407344877774) (lf 1130500274499485732) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 7231952427191074488352) (lf 14161240211)) (node (lf 3959857203) (lf 900818886352961588) (lf 3959857203) (lf 3959857203)) (node (lf 16711868629) (lf 1026937271729553492) (lf 16711868629) (lf 16711868629)) (node (lf 2056411) (lf 16846143582) (lf 2056411) (lf 2056411))) (node (node (lf 120407194820755) (lf 1053928081825726492) (lf 828759092217905194) (lf 120407194820755)) (node (lf 35737953542185) (lf 100064014368822) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 1103463281693196296) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 96766150443016) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3539291) (lf 6789095454835348815892) (lf 1597603)) (node (lf 1351717) (lf 123151745286184) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1035937872303685696) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789404901) (lf 1130500273559961622) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 253969) (lf 1116991672963498036) (lf 8560117995003019984918) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8043618180232095678508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 8634058121173113978952) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 1130504672680280102) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 136348771008632) (lf 6789149506826970382372) (lf 14295670933)) (node (lf 11363446580124630417428) (lf 918833288486420532) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2040033) (lf 9150621006130030886998) (lf 2040033) (lf 2040033)) (node (lf 1040449) (lf 6493884492663606050824) (lf 1040449) (lf 1040449))) (node (node (lf 88521223397525) (lf 963856090620674076) (lf 7231979457584931782704) (lf 88521223397525)) (node (lf 105016045559963) (lf 9150548930943806783542) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 8560289124092278980616) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 8560027921910960783380) (lf 13221568645)) (node (lf 1026919682631049378) (lf 1008918473160097832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595131529) (lf 1026937269984591936) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 1103483074110750746) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 8560027925209495666714) (lf 1140957193)) (node (lf 103365704188044) (lf 8855355984270085161004) (lf 103365704188044) (lf 103365704188044)) (node (lf 5839151171) (lf 1080973870188331080) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 134706147213354) (lf 1728691) (lf 1728691))) (node (node (lf 10134659209) (lf 8633850931400998748188) (lf 8781478931584518651940) (lf 10134659209)) (node (lf 34638441930791) (lf 1026919679543509044) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 1080983765792981082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 6493929528659879837704) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615890572) (lf 1053928083168247836) (lf 111063023042616) (lf 8117414157133615890572)) (node (lf 35738356244535) (lf 9150639002936354357302) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 1130493675819008012) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375413) (lf 6051252709085342334988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 8191237155624174780436) (lf 9740061023700435124228)) (node (lf 126455045701766) (lf 1035951066443415592) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416439491) (lf 1026943867054456896) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 1130500274231050272) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 792721505079361672) (lf 1035937874786959432) (lf 127553684439066) (lf 792721505079361672)) (node (lf 35737416605737) (lf 9150620983040286703660) (lf 35737416605737) (lf 35737416605737)) (node (lf 186922681532436) (lf 9150611993433217990732) (lf 186922681532436) (lf 186922681532436)) (node (lf 7986667575) (lf 1130525564609478712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 6789194543922755797030) (lf 1269787)) (node (lf 135802505322663) (lf 8412553067204515938358) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 1117015861346893920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 6125057697579801018376) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 963869282075574312) (lf 127556905664586) (lf 10671579287)) (node (lf 35738356228129) (lf 102263037624378) (lf 35738356228129) (lf 35738356228129)) (node (lf 135805726957799) (lf 1130534357749841932) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309887) (lf 8191102043237306908684) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 104463000387596) (lf 1204357)) (node (lf 15100813457) (lf 102258876825640) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 1035930177333149754) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 1130525562193559572) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 116553870016523) (lf 8560036930209727168534) (lf 112709673787525)) (node (lf 57727649128457) (lf 8264952087519248678956) (lf 57727649128457) (lf 57727649128457)) (node (lf 120960038027404) (lf 136347898544192) (lf 120960038027404) (lf 120960038027404)) (node (lf 925745) (lf 16443015204) (lf 925745) (lf 925745))) (node (node (lf 10182836931262867980292) (lf 123154631475296) (lf 104464342564896) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 981883680853590068) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 1053958869493825620) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 16846274670) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 8412616103305648078876) (lf 12348489770) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 900819989488533558) (lf 12416639157) (lf 12416639157)) (node (lf 15101321437) (lf 1130488177992351752) (lf 15101321437) (lf 15101321437)) (node (lf 3178785) (lf 8191183105831576469512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 6125039689778361270292) (lf 1409359877)) (node (lf 55528894341157) (lf 131948912050216) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 954875276826345536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 16442900502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 107762206408726) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 918828887084367916) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932489) (lf 9150593976835685220424) (lf 7583932489) (lf 7583932489)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 85766202261532) (lf 8560036937906308562980) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 8265105214304626065460) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 1117010363788755030) (lf 52232909840411) (lf 52232909840411)) (node (lf 925793) (lf 7453115184498247565320) (lf 925793) (lf 925793))) (node (node (lf 103914386186389) (lf 8486511165991677591580) (lf 111062486171696) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 9150566945342316298294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442819) (lf 1130514566271811592) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1071938082556952596) (lf 11074183301)) (node (lf 1026919682631049348) (lf 112158642372648) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979623499) (lf 116556688949312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 16442933274) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 123154362794048) (lf 792718200034115610) (lf 2214731785)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8265105227498765598796) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 16443113520) (lf 2007253) (lf 2007253))) (node (node (lf 1237129) (lf 810733699129049116) (lf 8191237164420267802660) (lf 1237129)) (node (lf 93696104730989123407855654) (lf 9150639001836842729524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853205) (lf 8855464099248444571744) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 5903651732698609958920) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 963864884028997672) (lf 8560199078488010473528) (lf 4228128799)) (node (lf 69823216705583) (lf 1116992771602710582) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099005867797004484) (lf 137998104870924) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3506485) (lf 87970325725196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 130851816718356) (lf 9740205152083120300038)) (node (lf 31338833174565) (lf 123153758814248) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 1117015860944044096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 1130507970812559392) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812127763) (lf 109960223506504) (lf 8560027928508030550048) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 1053936879261270060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295802005) (lf 9150639015030982262860) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 8043618171436002656284) (lf 7010591501604692099110) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 837769594705231926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 1053967665586847844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 8191093033839028895752) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1035926877187244072) (lf 130857453863016) (lf 14966579351)) (node (lf 35737953509409) (lf 9150503897146556252218) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805726941351) (lf 1130491477332590612) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 882782497342308364) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 7010555458514021908492) (lf 155653)) (node (lf 10625612834976808796176) (lf 837769590141796392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 8265105217603160948794) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365787996326) (lf 134700106858516) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 352267) (lf 123154362793995) (lf 7010456384819777716246) (lf 352267)) (node (lf 57727649128487) (lf 1053968763756265512) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996997) (lf 1117018059967332416) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090831) (lf 1103503965234642976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1008923973335646294) (lf 828750296124833824) (lf 10403094675)) (node (lf 11879678096) (lf 8043600170231632674868) (lf 11879678096) (lf 11879678096)) (node (lf 12618104422856248672278) (lf 9150548947436481200212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121032761) (lf 16845930564) (lf 8121032761) (lf 8121032761))) (node (node (lf 85232590957989897410068490) (lf 918820090991345692) (lf 8560145025396877279270) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 981884780365217846) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 1117019159881777254) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277079) (lf 91268592222216) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3473751) (lf 130851279847436) (lf 1335431)) (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1080966173606936634) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 1130488178931875862) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 6789194535126662774806) (lf 112711552835717)) (node (lf 32438747504683) (lf 6863008545114027376684) (lf 32438747504683) (lf 32438747504683)) (node (lf 778319) (lf 8412670170690432434248) (lf 778319) (lf 778319)) (node (lf 132507124957360) (lf 1103509463061299236) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14295408787) (lf 1117019160754192486) (lf 111061412429856) (lf 14295408787)) (node (lf 12550824099) (lf 1080962874132135988) (lf 12550824099) (lf 12550824099)) (node (lf 16711950549) (lf 8412724221582542372950) (lf 16711950549) (lf 16711950549)) (node (lf 8523735103) (lf 1130531064717836382) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143888236565) (lf 918820094346887196) (lf 15570108458) (lf 18143888236565)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 137997836435464) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 8560145008904202862600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 125905692565667) (lf 1008916274136809512) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 1035940071326974016) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 1103469879971020826) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1302667) (lf 954865384912748602) (lf 6125039693076896153626) (lf 1302667)) (node (lf 103915728511141) (lf 1026915279751872556) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473472877428752) (lf 9150611991234194735176) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2023635) (lf 138001057775658) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 85770363011100) (lf 7010555471708161441828) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 8412724202890844700724) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733373595) (lf 1026940570264436826) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 6493920521460625080328) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 9150611967044938924060) (lf 8191210153817619808312) (lf 103914386137229)) (node (lf 12685107373) (lf 9150593966940080570422) (lf 12685107373) (lf 12685107373)) (node (lf 57731139264549) (lf 1130484879725854732) (lf 57731139264549) (lf 57731139264549)) (node (lf 3457325) (lf 8559964867118130970636) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3424627) (lf 101165002326036) (lf 188423)) (node (lf 88858040197222780681601030) (lf 981902372551442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 1117010363385823296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 137454725906634) (lf 1130534358689366042) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 401425) (lf 136348502523968) (lf 7231952423892539605018) (lf 401425)) (node (lf 4228243495) (lf 8855446056262632734764) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 981896877409255500) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1103486374658949176) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220745) (lf 819740898383806492) (lf 130852890460196) (lf 1220745)) (node (lf 135802505339063) (lf 837769590544482358) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 9150621011627589025888) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 6125039683181291503624) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 130854635290686) (lf 4228112407)) (node (lf 105015911309471) (lf 981886979388473402) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7231862344203410636812) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 7010591487311040937996) (lf 286731)) (node (lf 10625756967207516209168) (lf 963870381587218472) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161633475) (lf 8634058113476532584506) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1103486372243030036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 7010483406417541988374) (lf 1663115)) (node (lf 31339370061861) (lf 1080992560946429992) (lf 31339370061861) (lf 31339370061861)) (node (lf 1495237412451287052) (lf 1117019159478976576) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913796814) (lf 1103512761327796256) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1026943869403299936) (lf 96767761055776) (lf 12013723795)) (node (lf 131953275011216) (lf 9150404814656219037748) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038103) (lf 1008922873220038740) (lf 14967038103) (lf 14967038103)) (node (lf 16712016057) (lf 16443326538) (lf 16712016057) (lf 16712016057))) (node (node (lf 102814874558611) (lf 1008892084880932892) (lf 127554489745446) (lf 102814874558611)) (node (lf 35737953558569) (lf 1053942375476887606) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008928926708908190) (lf 1117024657439916144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 9127149576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8559964871516177481748) (lf 1597579)) (node (lf 12013854883) (lf 116553870213160) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 963880277192015936) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642281) (lf 1103473178237517846) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046280383705464964) (lf 94562295316487) (lf 7231952421693516349462) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 819749698637578284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8265105225299742343240) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 137999849701414) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 1117024658312331376) (lf 8560199065293870940192) (lf 14295474325)) (node (lf 31339638464533) (lf 8412616116499787612212) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040021) (lf 9150593984532266614870) (lf 2040021) (lf 2040021)) (node (lf 1040505) (lf 5682227753418909384712) (lf 1040505) (lf 1040505))) (node (node (lf 1279039888305635348) (lf 8265105201110486532124) (lf 101166881374256) (lf 1279039888305635348)) (node (lf 1414164371814629418) (lf 954863185017077814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130504670667014152) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 122054918258696) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3506535) (lf 7231862348601457147924) (lf 9463472261)) (node (lf 125905692565637) (lf 1117002666804314152) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477237857281671176) (lf 963886874261880896) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117024664621465800) (lf 1130494776270176282) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1695903) (lf 1053944574500093959) (lf 6125057707475405668378) (lf 1695903)) (node (lf 103365905588388) (lf 94566456229932) (lf 103365905588388) (lf 103365905588388)) (node (lf 5839167571) (lf 9150639012831959007304) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 138002265882666) (lf 2056371) (lf 2056371))) (node (node (lf 14429905047) (lf 7822194192156302082076) (lf 101166076067876) (lf 14429905047)) (node (lf 9002857884217955877012) (lf 9150593965840568942644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410684874907) (lf 9150639022727563657306) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 5903633718300100444168) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 1035913684658733084) (lf 7453367412465659838520) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 8855473083357955145782) (lf 12684992669) (lf 12684992669)) (node (lf 13134550210374361710628) (lf 1103469879031496716) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244337) (lf 6789095450437302304780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3408249) (lf 104463537258516) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1117012562409111592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1080983764853276736) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 1130494776672829472) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715081) (lf 8456241163) (lf 8191210137324945391642) (lf 10805715081)) (node (lf 26941189365801) (lf 9150611975841031946284) (lf 26941189365801) (lf 26941189365801)) (node (lf 186922681647172) (lf 9150593979034708475980) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523800631) (lf 16845832248) (lf 8523800631) (lf 8523800631))) (node (node (lf 1515681) (lf 8264961085922410414108) (lf 11140415526) (lf 1515681)) (node (lf 105015642841239) (lf 7896044233139708969014) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265136760400524181660) (lf 1053965466563592288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162383) (lf 87970057289736) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 900818886352863272) (lf 127556503011396) (lf 10805829783)) (node (lf 12819284126) (lf 1053944574500143162) (lf 12819284126) (lf 12819284126)) (node (lf 13208400238713586335782) (lf 1130525561656688652) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211583) (lf 7010510422517748121612) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8560117989505461846028) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1035927976698888232) (lf 10805813393) (lf 10805813393)) (node (lf 42336097181763) (lf 1008908579568877626) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454243913) (lf 16845537300) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 9328656424) (lf 6789140491931134230550) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 131949851967528) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 128651317035072) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1103483074781839396) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1117015862219309152) (lf 101165807632416) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 918833285130879028) (lf 3959873587) (lf 3959873587)) (node (lf 1761493) (lf 9150621005030519259220) (lf 1761493) (lf 1761493)) (node (lf 2056379) (lf 16443572328) (lf 2056379) (lf 2056379))) (node (node (lf 120409073901723) (lf 1080949679992602652) (lf 855780690384781354) (lf 120409073901723)) (node (lf 66524816023605) (lf 8265042165009354391606) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 1130484879457419272) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 8560081958509419560968) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7010456383720266088468) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 125351036977192) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 1080973869248479296) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 1130504671606538262) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385055) (lf 837769595577647158) (lf 104463671476246) (lf 385055)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 130856783569098) (lf 9150566955237920948296) (lf 130856783569098) (lf 130856783569098)) (node (lf 1666396739890462770) (lf 1130507971215212582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626117) (lf 774704900767809564) (lf 7010510435711887654948) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040009) (lf 1035945570495938646) (lf 2040009) (lf 2040009)) (node (lf 991345) (lf 6789032397843495747592) (lf 991345) (lf 991345))) (node (node (lf 88521223397517) (lf 9150566931048665137180) (lf 8781505959779352690736) (lf 88521223397517)) (node (lf 103916399648923) (lf 963870384271835190) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772475619) (lf 1130511267736879112) (lf 15772475619) (lf 15772475619)) (node (lf 3522857) (lf 6051198665889813790732) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 91269397528596) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1026932871938015272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012041) (lf 1035944469373550656) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 1130504671874973722) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 102263910547514) (lf 747682203357724698) (lf 2214731789)) (node (lf 846773498580074636) (lf 9150503889449974857772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151123) (lf 1117002667207360584) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 138004682096682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237141) (lf 8855211860285916020764) (lf 7231979450987862016036) (lf 1237141)) (node (lf 34638441930775) (lf 8855473082258443518004) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1117012562812010586) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 6789077433839769534472) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 9150666010240467468316) (lf 122058139484216) (lf 1302559)) (node (lf 69823350956091) (lf 1053942376819408950) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425509) (lf 1103473177566429196) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391797) (lf 6125039685380314759180) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 111060607123476) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 1053965465221333032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1035951066443415616) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833871) (lf 1103483074513403936) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 1080973871060746312) (lf 6125057710773940551712) (lf 1204243)) (node (lf 62125695672361) (lf 1035922480751755308) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 1026932873683042380) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 1103509464403476536) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 819740902544556060) (lf 96768163708966) (lf 50029725442067)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 8855473108646722584676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 6493992579054663139336) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 981883680853491752) (lf 130855440597066) (lf 12819095707)) (node (lf 35738356162593) (lf 9150485882748046737466) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 1103466581033435156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 792710503452721164) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8560145011103226118156) (lf 1335429)) (node (lf 1008894837821505680) (lf 954865381221548072) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042054213) (lf 8855491099955487916090) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 1103509461987557396) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293082253) (lf 123154362794024) (lf 792716001010860054) (lf 95118293082253)) (node (lf 57728185999369) (lf 8633886968994110799916) (lf 57728185999369) (lf 57728185999369)) (node (lf 990904631520952460) (lf 8265060189303468556360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 16845668388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981046450943836164) (lf 1035953267949748324) (lf 8191210140623480274976) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1008905279020466228) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 1117009264277127252) (lf 16711868617) (lf 16711868617)) (node (lf 2007229) (lf 1130525565817438282) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539944263818) (lf 9150485866255372320796) (lf 1044936275599491114) (lf 8043618172539944263818)) (node (lf 136901614297269) (lf 7896125297933001785398) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321377) (lf 1130491476527284232) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 8560117987306438590472) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 6789122476433113088020) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 136347495432232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 963882476215304256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 16845553686) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 1035927979182309430) (lf 127553416003606) (lf 1187979)) (node (lf 26941055082509) (lf 954857684640202796) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096333) (lf 1008916276150272072) (lf 7584096333) (lf 7584096333)) (node (lf 2007251) (lf 1130525563401519142) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 900805692213231644) (lf 828752495148089380) (lf 1237015)) (node (lf 99517816152213) (lf 9150548929844295155764) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 925761) (lf 8559919828922833928200) (lf 925761) (lf 925761))) (node (node (lf 103914386186381) (lf 8634085118581622439964) (lf 127555160834096) (lf 103914386186381)) (node (lf 1126004373065261210) (lf 981884782781349942) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15772442787) (lf 1130525561388253192) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 6789194534027151147028) (lf 13221666949)) (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 981902372551442496) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 16845586458) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 123151745286155) (lf 10335109146) (lf 3288473609)) (node (lf 7449485359) (lf 963864886713696300) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 16845766704) (lf 2007221) (lf 2007221))) (node (node (lf 1515671) (lf 8412526031313100505116) (lf 8560172045895129923620) (lf 1515671)) (node (lf 105015777091763) (lf 1053941277307781172) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 9150612004428334268512) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 6051225685288554807304) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 981879282806915112) (lf 8781695115361749106744) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 900822184887844922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099005867797004452) (lf 1130500272888872972) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522869) (lf 8560009903114404757516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3359103) (lf 8560289130689348747284) (lf 13490069641)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456714) (lf 123153758814272) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291503) (lf 1103489671583268896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570224147) (lf 981896878281670732) (lf 7010510433512864399392) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1053954471447314508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1130525565012131902) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 8633913981795782049820) (lf 101166210285606) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 900819985864589366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424664121374) (lf 9150666049822886068324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 8560027915313891016712) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 1053941275965161512) (lf 14966841503) (lf 14966841503)) (node (lf 4362543153) (lf 918836587021303866) (lf 4362543153) (lf 4362543153)) (node (lf 1108016365787996386) (lf 1103472078591655956) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3195211) (lf 9395585036) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 96766418878476) (lf 286725)) (node (lf 10625756950164884652048) (lf 100059853537320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 963872583295090746) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 137998641741844) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 774704907143184412) (lf 84672461881366) (lf 614411)) (node (lf 31338833174537) (lf 1080990361923141672) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 125352782102592) (lf 5167996941) (lf 5167996941)) (node (lf 132507192058063) (lf 1130525562998865952) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 1117010364661170262) (lf 10737762336) (lf 12013707411)) (node (lf 16107577516) (lf 8264961099116549947444) (lf 16107577516) (lf 16107577516)) (node (lf 1540295949585891350) (lf 9150566961834990714964) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1693419988264484920) (lf 1103492972534120516) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 87421711769747) (lf 954848888547180572) (lf 107763280150566) (lf 87421711769747)) (node (lf 35737953558581) (lf 1008906378532094006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008928926708973774) (lf 9150666053121420951658) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293463) (lf 8191102041038283653128) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3490135) (lf 8560289126291302236172) (lf 1597575)) (node (lf 11208532131) (lf 102263037575208) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1116994970625966138) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 1103469879702585366) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552966797) (lf 9060728872) (lf 96767089967126) (lf 112711552966797)) (node (lf 58827026571307) (lf 819749694476828716) (lf 58827026571307) (lf 58827026571307)) (node (lf 909391) (lf 9150539933640156676168) (lf 909391) (lf 909391)) (node (lf 16175136944) (lf 1130531060825522212) (lf 16175136944) (lf 16175136944))) (node (node (lf 99516339626131) (lf 126453166358630) (lf 122056528871456) (lf 99516339626131)) (node (lf 12550824083) (lf 1116991671687970868) (lf 12550824083) (lf 12550824083)) (node (lf 1843413) (lf 8486511197877514797142) (lf 1843413) (lf 1843413)) (node (lf 8523604031) (lf 1130534363252768862) (lf 8523604031) (lf 8523604031))) (node (node (lf 18143888236557) (lf 8855392004271011168284) (lf 15972810794) (lf 18143888236557)) (node (lf 34638576115755) (lf 918834387998048310) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181475939) (lf 1103478674856214536) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8781505937789120135176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 125906229436579) (lf 1026930672914726952) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899512329) (lf 1080976068271767616) (lf 4899512329) (lf 4899512329)) (node (lf 1117024664621465828) (lf 1130491477735243802) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695883) (lf 963872584167505978) (lf 6789122479731647971354) (lf 1695883)) (node (lf 97318390243469) (lf 1035922479140831276) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473472877395984) (lf 1026930674659786824) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023603) (lf 138001460477994) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 6641602571436743295004) (lf 96768029491236) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 8486511179185817124916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066955) (lf 9150621008329054142554) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 6789068426640514777096) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 1026906485403975708) (lf 8560145035292481929272) (lf 121506572181645)) (node (lf 12685107357) (lf 1008906380545622070) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 1130485979237498892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 6051225687487578062860) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3506547) (lf 8191183112428646236180) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 117656200593472) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 1103472079396962336) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 136347495432203) (lf 101165404979226) (lf 9731940489)) (node (lf 7449468967) (lf 1008900882987483180) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8412724216084984234060) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1130507972423172152) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515669) (lf 7379517370382741323804) (lf 8560289139485441769508) (lf 1515669)) (node (lf 101717107859607) (lf 7379535399074901999670) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1035951068054077536) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 6493974564656153624584) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 94566456066088) (lf 8560289153779092930622) (lf 6375596055)) (node (lf 105015844192414) (lf 1008908577555349562) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029942616103) (lf 1103492968776024076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 8191093036038052151308) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 7231952416195958210572) (lf 286739)) (node (lf 10805829789) (lf 981884780365135912) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 8855419042361449857082) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 98965375057960) (lf 87970996813846) (lf 1155085)) (node (lf 26940786647049) (lf 1117021358502264872) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 126452293746752) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436268750) (lf 1130534359092019232) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14161207443) (lf 1035951068926492768) (lf 8781442900588476366880) (lf 14161207443)) (node (lf 1466419) (lf 819754096684089396) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 8855464092651374805076) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933496) (lf 16845979722) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 1026906483658850332) (lf 130853024677926) (lf 120407060603027)) (node (lf 66524816023607) (lf 1080963973643763766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008928926440472734) (lf 1103458883646619656) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244315) (lf 6789194527430081380360) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3473755) (lf 6051225691885624573972) (lf 1335443)) (node (lf 15235080355) (lf 117653516058664) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 1008916274136809536) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129453998121) (lf 1130494776001740822) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046286980976582794) (lf 1116987274916986924) (lf 101165136543766) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 837764092986343468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 963880279876485192) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 1130500274633703462) (lf 811091) (lf 811091))) (node (node (lf 12147925125) (lf 136348502573176) (lf 8560289137286418513952) (lf 12147925125)) (node (lf 1387139475112869924) (lf 9150485879449511854132) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711950537) (lf 1008923972731666518) (lf 16711950537) (lf 16711950537)) (node (lf 1040497) (lf 5903588682303826657288) (lf 1040497) (lf 1040497))) (node (node (lf 1279038238836817932) (lf 8855401011470265925660) (lf 8191183127821809025072) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 8265105215404137693238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 1103486371437723656) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 127552476479496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 90169885884436) (lf 10000343173)) (node (lf 125906229436549) (lf 109959619084328) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 981901273039798336) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 137999044395034) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927828394321723526) (lf 1053944576715079738) (lf 6789140494130157486106) (lf 927828394321723526)) (node (lf 96768634421388) (lf 900814491930394668) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 1053952272424058952) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 138003608223786) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 8043555121041219354652) (lf 8191183121224739258404) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 1008905281033994292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 1053962168028708954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 6124994647185017716744) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 8855491083462813499420) (lf 8191237175415384080440) (lf 8117414157133615939724)) (node (lf 851282596235411612) (lf 9150620988537844842550) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1603336999258325028) (lf 1130491476795719692) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260721) (lf 7010456379322219577356) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3449251) (lf 107762072190996) (lf 1122313)) (node (lf 127005875298467) (lf 119855223881768) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1117012562409111616) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574823) (lf 134700912164896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 9329164352) (lf 107762474844186) (lf 11879456905)) (node (lf 35737416622125) (lf 1026915281496997932) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647124) (lf 1008918475173527628) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798679) (lf 1130514569493037112) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515657) (lf 8412535038512355262492) (lf 909818389160345638) (lf 1515657)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8191075019440519381000) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 918833285130780712) (lf 130855037943876) (lf 12819112095)) (node (lf 105015844192414) (lf 1080966172667019322) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407277777123) (lf 1130531059214909452) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244351) (lf 91268860657676) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 8781478918390379118604) (lf 1106053)) (node (lf 15100813469) (lf 1116992771199516712) (lf 15100813469) (lf 15100813469)) (node (lf 55530505150531) (lf 1026922978078392378) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243881) (lf 1103492969312894996) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 109960491499560) (lf 7010501420816051503126) (lf 81000834017446539126980612)) (node (lf 31339370061833) (lf 136347898544168) (lf 31339370061833) (lf 31339370061833)) (node (lf 120960038027460) (lf 1117024657037197376) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210993) (lf 1130507971080994852) (lf 7584210993) (lf 7584210993))) (node (node (lf 1220629) (lf 123154363039840) (lf 8560118000500578123808) (lf 1220629)) (node (lf 12282405043) (lf 954862082686713908) (lf 12282405043) (lf 12282405043)) (node (lf 15101255881) (lf 1035944470984310868) (lf 15101255881) (lf 15101255881)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413))) (node (node (lf 120409073868947) (lf 1116978477548437532) (lf 882802288551657514) (lf 120409073868947)) (node (lf 66524279119913) (lf 8855337975369133785142) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338081) (lf 1103464381204840456) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 7010591485112017682440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3318163) (lf 84672327663636) (lf 1089541)) (node (lf 55528357437477) (lf 126450682822696) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 1117002666804314176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659657) (lf 1130507970141470742) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647199) (lf 100059853537291) (lf 8191210135125922136086) (lf 647199)) (node (lf 26941055131685) (lf 837764097147093036) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510207049) (lf 981894678385999944) (lf 6510207049) (lf 6510207049)) (node (lf 2023669) (lf 16443031590) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 810733698323644444) (lf 91270471270436) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 9150539922645040398388) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1117015867253227720) (lf 9150639020528540401750) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991329) (lf 7010393326728413020168) (lf 991329) (lf 991329))) (node (node (lf 103914654638235) (lf 981870489130188828) (lf 107763951239216) (lf 103914654638235)) (node (lf 105015911276699) (lf 8265123229802647207990) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 16442785800) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 792714901499232276) (lf 11074117765)) (node (lf 1026919682161262724) (lf 1080976068271767592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127556839309448) (lf 1053958868151468096) (lf 127556839309448) (lf 127556839309448)) (node (lf 1630363545429098538) (lf 1130507970409906202) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 119856096297024) (lf 91269800181786) (lf 3288473613)) (node (lf 3288719403) (lf 918828890439909420) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 1130504673351368752) (lf 2040053) (lf 2040053))) (node (node (lf 10805764233) (lf 9150359765465805717532) (lf 107763145932836) (lf 10805764233)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 8486529217773582450784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 82472499068936) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 1116978477951549468) (lf 127555697705016) (lf 2214846491)) (node (lf 69823350956087) (lf 9150666024534118629430) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 1130494775330652172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 6789122472035066576908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 122055723565076) (lf 79791760605864921497911300)) (node (lf 126456052375686) (lf 1080987063388209192) (lf 126456052375686) (lf 126456052375686)) (node (lf 129207314768067) (lf 1053965465221333056) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 1130504672277626912) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 6789140497428692369440) (lf 1543675923)) (node (lf 62126769446957) (lf 8855491092258906521644) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 8855473095452583051340) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 16443228222) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 837755296893321244) (lf 7453277330577507614758) (lf 50031738724379)) (node (lf 135801968320663) (lf 8633913996089433210934) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909938767) (lf 9150621013826612281444) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 6789140484234552836104) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1008905279020367912) (lf 127558247841886) (lf 14966579355)) (node (lf 4362592305) (lf 900822188511789114) (lf 4362592305) (lf 4362592305)) (node (lf 135805324288167) (lf 1130488178797658132) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 828739301008556044) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 107761535320076) (lf 1597573)) (node (lf 1335331) (lf 981886979388424232) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9150639005135377612858) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 1103512760522489876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 125353654517800) (lf 10066673686) (lf 112710479126669)) (node (lf 89464347826477860678582308) (lf 8855247897879028072492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120960037978252) (lf 8633995070778330677320) (lf 120960037978252) (lf 120960037978252)) (node (lf 16175186152) (lf 1130514568150859812) (lf 16175186152) (lf 16175186152))) (node (node (lf 10182981059645083369476) (lf 1117018061242564708) (lf 8560145022098342395936) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 1026919677798383668) (lf 12550856883) (lf 12550856883)) (node (lf 1761481) (lf 8486484176279750525014) (lf 1761481) (lf 1761481)) (node (lf 1810621) (lf 1130531063375659082) (lf 1810621) (lf 1810621))) (node (node (lf 8043618171440365453450) (lf 900805695837372444) (lf 882809985133166634) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 8043699250522946633782) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 1103472077786349576) (lf 15101304993) (lf 15101304993)) (node (lf 3244321) (lf 8781478916191355863048) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 7010483405318030360596) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 8456241192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 981896874993221696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 1130514567211335702) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 130851950936086) (lf 1187975)) (node (lf 1351106279510458404) (lf 963864884029161516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096329) (lf 8486529204579442917448) (lf 7584096329) (lf 7584096329)) (node (lf 2007219) (lf 1103512761730449446) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 1008892084880736284) (lf 855774093314965540) (lf 10256632915856606773254)) (node (lf 103916265447589) (lf 963869284760207412) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558297154224275482) (lf 8634085152666482901082) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 794689) (lf 5682263782215928414216) (lf 794689) (lf 794689))) (node (node (lf 121506572230797) (lf 8855446047466539712540) (lf 8781695110963702595632) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 8412724203990356328502) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8634112179769926238370) (lf 1130531058946473992) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309867) (lf 81373255860236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 96766955749396) (lf 13221798021)) (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607107) (lf 1008923970718318656) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126030764498763978) (lf 1130514567479771162) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 139273) (lf 125353654517824) (lf 6789194537325686030362) (lf 139273)) (node (lf 3154468903) (lf 8634058105779951190060) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 963882478899740748) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1130514568956166192) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 9150395794262824747036) (lf 111061680865316) (lf 10805747849)) (node (lf 101717107957927) (lf 9150666023434607001652) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1026943868799320160) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 6493947543058389352456) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 107764890763326) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 918836583665762362) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003056068993060733092) (lf 1130507969470382092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359031) (lf 6125057699778824273932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 5903651740395191353366) (lf 900799099506311300)) (node (lf 57727112241189) (lf 1080989262411497512) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058123378647646346) (lf 1035953265466703936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110621361578709332567638062) (lf 16442982432) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3422773267) (lf 1035940073810214988) (lf 91270202834976) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1080958477025542188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1130531062570352702) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590831888008332066826) (lf 9150422815860589019164) (lf 8560118003799113007142) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 918834384642506806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195735) (lf 1117018060370149476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 1080962874132037672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543137) (lf 9150539925943575281722) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266394278) (lf 1130493676355878932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260747) (lf 909804095509184524) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 8560081960708442816524) (lf 548869)) (node (lf 87046201075363972919820304) (lf 918834384642424872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 8265123232001670463546) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1103483073708097556) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 954848891969896476) (lf 8191048005539336503318) (lf 1155211)) (node (lf 57728185999399) (lf 1117019159478976552) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 1053968763756265536) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 1103509462792863776) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 1071944679626719264) (lf 14161191059)) (node (lf 131953275011216) (lf 8412535051706494795828) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038163) (lf 981901275455766612) (lf 14967038163) (lf 14967038163)) (node (lf 16712130793) (lf 1103503967650562116) (lf 16712130793) (lf 16712130793))) (node (node (lf 102815008792731) (lf 963856087936139292) (lf 111061815083046) (lf 102815008792731)) (node (lf 31339772813353) (lf 1026920777310011446) (lf 31339772813353) (lf 31339772813353)) (node (lf 8265145767599913156766) (lf 1080992561886003306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326231) (lf 8560036922513145774088) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3359067) (lf 6051207677487115059220) (lf 1204363)) (node (lf 12013838499) (lf 109955995140136) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 918844280247222336) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139051561) (lf 1130491477466808342) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6346382602072256233604) (lf 9329164328) (lf 8560081966206000955414) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 954873080621727816) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1130534359360454692) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 1117021359777448042) (lf 127554087092256) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 98964502741044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711852233) (lf 8634085150467459645526) (lf 16711852233) (lf 16711852233)) (node (lf 69826438225983) (lf 1130534363923857512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 7010591507102250238000) (lf 15944730714125)) (node (lf 34638576050203) (lf 8412670160794827784246) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1130500272620437512) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 107761266884616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 6789140490831622602772) (lf 4630683653)) (node (lf 99517413499013) (lf 1035937872303685672) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1117004865827602496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 1130493676758532122) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1302663) (lf 981886982677020730) (lf 7010483408616565243930) (lf 1302663)) (node (lf 103915728511117) (lf 1053936877918748716) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473472743178256) (lf 9150620998433449492552) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 2056419) (lf 2007082) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 774704902110019612) (lf 7010591500505180471332) (lf 12282159251)) (node (lf 9002857885867424759956) (lf 8634085131775761973300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 1035947769519194202) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 81372987424776) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 8855473069064303984668) (lf 8781505964177399201848) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 8486529194683838267446) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339076) (lf 1103466580496564236) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178801) (lf 6125012663782550487052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3252619) (lf 8560117993903508357140) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 1117010363385823272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 1008926169741606976) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 1130493677161185312) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 136348770959424) (lf 8191183115727181119514) (lf 10805715085)) (node (lf 7449600047) (lf 8634103141776224976940) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 8486511192379956658252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 1103489673193881656) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458889) (lf 7527091322972686172188) (lf 828753594659717158) (lf 12416458889)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 8855491120846208843872) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 6789122469836043321352) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 819754091852234792) (lf 111063828348996) (lf 6375858207)) (node (lf 12819316918) (lf 1026922976333267002) (lf 12819316918) (lf 12819316918)) (node (lf 13208400242012188368994) (lf 1130514566540247052) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3473723) (lf 8560027917512914272268) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 101164465455116) (lf 548883)) (node (lf 123705863954589) (lf 1008906378532012072) (lf 123705863954589) (lf 123705863954589)) (node (lf 1017928978064244931) (lf 9150566947541339553850) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273498665) (lf 1103489670777962516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42334217805837) (lf 100064886702120) (lf 8560009908611962896406) (lf 42334217805837)) (node (lf 31338833158153) (lf 128651317035048) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713566560397) (lf 1080992560946430016) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 137999715483684) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 1080987064931844192) (lf 7010591498306157215776) (lf 12013756563)) (node (lf 3691421747) (lf 837768495193604148) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 9150611997831264501844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 16443490398) (lf 2056427) (lf 2056427))) (node (node (lf 120409073885339) (lf 1035913683047809052) (lf 8560289140584953397286) (lf 120409073885339)) (node (lf 66524279136297) (lf 1116992771199598646) (lf 66524279136297) (lf 66524279136297)) (node (lf 1004422578034032798) (lf 1130480481410842632) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3490139) (lf 6125012668180596998164) (lf 1597587)) (node (lf 1017911383462019235) (lf 119852807749672) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377247941) (lf 1026930672914726976) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 137998775959574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980775231620) (lf 98965375156276) (lf 8191183113528157863958) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 7527109346167288709164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 8265123239698251857992) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1103483074916057126) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 136347898544139) (lf 6494001601647080685604) (lf 14295408773)) (node (lf 1387139475112869908) (lf 9150503893848021368884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1843401) (lf 1026938371241181270) (lf 1843401) (lf 1843401)) (node (lf 1040481) (lf 6051162634893771505672) (lf 1040481) (lf 1040481))) (node (node (lf 1279039888305586188) (lf 9150548916650155622428) (lf 8560118009296671146032) (lf 1279039888305586188)) (node (lf 1414162721943142426) (lf 8634040096878999814198) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 130851011411976) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 8191093040436098662420) (lf 11074084997)) (node (lf 810742502000967812) (lf 954875276826345512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490495625) (lf 1008922871206674496) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 1130500273828397082) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 1080966174479351866) (lf 90170288537626) (lf 1187857)) (node (lf 103365905588364) (lf 8265060173910305767468) (lf 103365905588364) (lf 103365905588364)) (node (lf 6107619411) (lf 9150666034429723279432) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 138004279394346) (lf 1859763) (lf 1859763))) (node (node (lf 10805764245) (lf 8412490002516081475612) (lf 8560118002699601379364) (lf 10805764245)) (node (lf 1499191) (lf 9150611980239078457396) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9150666044325327929434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 675614713715015688) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 9150638988642703196188) (lf 8560172056890246201400) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1035927978309894198) (lf 1564735) (lf 1564735)) (node (lf 1603338648727093284) (lf 1103472078054785036) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309873) (lf 84671790792716) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 7453367392674450538516) (lf 40134926016521)) (node (lf 100066766635142) (lf 1026943867054456872) (lf 100066766635142) (lf 100066766635142)) (node (lf 129207314784459) (lf 119855223881792) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574799) (lf 137999447048224) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 1026930675532202056) (lf 111061009776666) (lf 11879587985)) (node (lf 62125695688749) (lf 8855473077860397006892) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531270608053633044) (lf 8634103159368411021388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 1103503966845255736) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302433935496) (lf 8855256896282189807644) (lf 999890383049932838) (lf 828750302433935496)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1080987064327864416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 8560009900915381501960) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 954862082686615592) (lf 122059347443786) (lf 14966595743)) (node (lf 35738356228145) (lf 1116994970222854202) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608643239) (lf 1103512759985618956) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277119) (lf 7453232280287582666764) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 7231979437793722482700) (lf 1138821)) (node (lf 123705863938193) (lf 100064014286888) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 9150620990736868098106) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 1103503964429336596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 112159246352424) (lf 91269531746326) (lf 95117487743109)) (node (lf 57728186064937) (lf 810742495222071340) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713499443340) (lf 131949851967552) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161841) (lf 1103489671851704356) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801187861) (lf 123153758814219) (lf 7231979448788838760480) (lf 46732801187861)) (node (lf 12550840499) (lf 963869282075672628) (lf 12550840499) (lf 12550840499)) (node (lf 16711950551) (lf 9150639019429028773972) (lf 16711950551) (lf 16711950551)) (node (lf 2056381) (lf 16443621486) (lf 2056381) (lf 2056381))) (node (node (lf 6862900449933387776138) (lf 85770363207708) (lf 855785088431357994) (lf 6862900449933387776138)) (node (lf 66524816023593) (lf 9150485880549023481910) (lf 66524816023593) (lf 66524816023593)) (node (lf 794657) (lf 1130485978969063432) (lf 794657) (lf 794657)) (node (lf 3522845) (lf 101164197019656) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3514795) (lf 6051252713483388846100) (lf 872488965)) (node (lf 55528894308389) (lf 128649974513704) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 109959619084352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803303) (lf 1103489670912180246) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647215) (lf 981884783653765174) (lf 8560145016600784257046) (lf 647215)) (node (lf 26941055131661) (lf 900814488306450476) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510190665) (lf 8486511190180933402696) (lf 6510190665) (lf 6510190665)) (node (lf 2056437) (lf 16845684774) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 819740897712603164) (lf 8191102056431446442020) (lf 117110136283269)) (node (lf 101716973740197) (lf 954862085505450036) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1080981566769725526) (lf 1794139) (lf 1794139)) (node (lf 991297) (lf 76974940848136) (lf 991297) (lf 991297))) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 8781532981377116962864) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 8634058111277509328950) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007331) (lf 16845438984) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 6789068428839538032652) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 9932455956) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1117004865827602472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 1103489671180615706) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139277) (lf 123151745286151) (lf 8191102050933888303130) (lf 139277)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 954875279644983372) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 1319063) (lf 774704906270769180) (lf 7453367401470543560740) (lf 1319063)) (node (lf 34638307581975) (lf 1035926878798266420) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 8634103170363527299168) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8191029983444245594120) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 94562295316520) (lf 130854232637496) (lf 2214846487)) (node (lf 69823216705591) (lf 1080963974583681078) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 134699569987596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 7010483400919983849484) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 127553281785876) (lf 9740205152082650513412)) (node (lf 26940786663461) (lf 1117015860944044072) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1080987063388209216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 1103486373048336416) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 1117002668079775816) (lf 90170691190816) (lf 1812111379)) (node (lf 62126769446953) (lf 9150638997438796218412) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804037) (lf 9150621000632472748108) (lf 14832804037) (lf 14832804037)) (node (lf 16712130743) (lf 16845881406) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 8560081975002093977638) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 9150422830154240180278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 1035953267077333092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 90169080578056) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 1026919677798285352) (lf 130856782774366) (lf 12819095703)) (node (lf 4362592289) (lf 8043699252721969889338) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 1103469879568367636) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 855760899175432204) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8560172032700990390284) (lf 1138823)) (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1053944575842664506) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227529) (lf 1130534358286712852) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 999881586956910614) (lf 112711552868493)) (node (lf 89464347826477860678582280) (lf 9150395803058917769260) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 132507124957360) (lf 1103503965503078436) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10537312403) (lf 1053968765970890854) (lf 107762877497376) (lf 10537312403)) (node (lf 12282388643) (lf 1035926877187342388) (lf 12282388643) (lf 12282388643)) (node (lf 2040023) (lf 9150566962934502342742) (lf 2040023) (lf 2040023)) (node (lf 137455329837244) (lf 1130534361910591562) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 8043618172539877081226) (lf 8633995046589074866204) (lf 1044942872669356074) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8265060179407863906358) (lf 16711622837) (lf 16711622837)) (node (lf 123709958095008) (lf 1130493675550572552) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277089) (lf 104462731952136) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 87970862596116) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 918844280247222312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167501956) (lf 1008918473160097856) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132506789388489) (lf 1130525562327777302) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1302673) (lf 102263910039610) (lf 8560289131788860375062) (lf 1302673)) (node (lf 1351104630041640972) (lf 981879282807078956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396644405983100600336) (lf 8634103157169387765832) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044682629126) (lf 1026906483658653724) (lf 882795691481841700) (lf 10256777031044682629126)) (node (lf 103916265447573) (lf 9150566944242804670516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558295504352788506) (lf 9150593986731289870426) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 5903624711100845686792) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1008892086894460956) (lf 7231979461982978293816) (lf 88521223348365)) (node (lf 1126004372998078618) (lf 8486511180285328752694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 7453151215494289850380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8560081965106489327636) (lf 1105927)) (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 1026938369496236096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 137454927306978) (lf 1130525562596212762) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 3288604689) (lf 126453166161984) (lf 96767358402586) (lf 3288604689)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 8634058123372137234508) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 1130525564072607792) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319061) (lf 810733703289798684) (lf 122056797306916) (lf 1319061)) (node (lf 105015777091751) (lf 1080962875072053300) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 8634112177562782056544) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 84671522357256) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1035922479140667432) (lf 8560172060188781084734) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 954865381221597242) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 1103489670241091596) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408183) (lf 6789140486433576091660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106507) (lf 100064618266635) (lf 6051225692985136201750) (lf 106507)) (node (lf 31339370061863) (lf 1117018059967332392) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 1053967664244621376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332299202606) (lf 16845635616) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570256915) (lf 1117004867103031372) (lf 8560036935707285307424) (lf 5570256915)) (node (lf 91882494649641645491159056) (lf 1116987274044571692) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65427317907479) (lf 1080976069211586636) (lf 65427317907479) (lf 65427317907479)) (node (lf 1117028512710705334) (lf 1130534361105285182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590957989897477251082) (lf 837755301054070812) (lf 104464745218086) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 954863182198341686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 9150639029324633423974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 6789149491433807593480) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1116991671687872552) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 954865384040333370) (lf 4362477601) (lf 4362477601)) (node (lf 1071984270166999206) (lf 1103473178103300116) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293515) (lf 1071933684510441484) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p37380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36c14a8e5325ea03e43a4c7490ee138a636386bf0bf537f639f8e711c9e3b047188edf05c2018c07c84ab15d304f43c087470ede4a52573c7730f9f0bf43a5c74b0f9d2b7671982951b2d2a6e16d929b00c638ea39fc08101063932151c71305460fa20dfc087037e4a42152c8750ef90a8e1528717010e0b2c0358f190e2a1b2c36386bf0d6e02fc0e981fb03ee07cc0f68add01060b846fe873f04de09c41af83451daa012c03e80ab014e06840e5811f0066107c2ef85fb0c7238a454d82b505462a760708e7095371c3c573823715422a6c3348a9c85470ad47388e311dbe12ac1514ae78e1e2b9c576866915d138a6729828b1c9d37f67488e291c8e399c75080df09564aec04381a10346029c0298dfc8e7f3c640438add05c2020c0f681f303ee07ec0e980bf0e2e0b2c39f8e711c9e38c476f84ab25be369c02580a70342038495dc06325754b7e031803b01b24a5e03888ab81724a5c3a9473f9e320a9456e822103da07dc0fd81d30e2e0b2c03582b50ffa038c73f82e101064b7c3e3873f0ed61ed415692f507f222ac565867701714bd67198ef100c612ac05c52df85c21a5417d4add83da07cc0fb81fb03a61c4c7608e4d1c5e3b3473782db010203e403184ab01be2a0e05c876f0e8e1e0496f83e6943f01ac3fec35f04dd0a9638b808705963c6438a87110e1e006c0168031256e287c95080bf0196074c0fd81ed0156029c23f81cb0902068415281f715050a9601692b7043a1c5c165808305c24bd403187fd15ba393c76f8edd01f212ac29c865108c60a940be52f790b21e3a56ec28d05160ad43a18eed02c236e23a1c2e101061c4438784a90ca22b7415687b70e861db405c80df1c8a14e474247fd9d22391c7338ea11d3a03e406f87fc9dab4bdc6d3828f1da94bde146828b1b554bd638b82cb0e264bcc1f6835f06de38cc718828b1c514bce01692b700621c4438780cb03f607dc23f8e311c52388c71e8e3f056a194429c8adc95074bcc7174a1f80361c5c04382cb1e321c4c93a836f04da277c5418a1f1c5e4b3c055848124e2021c01887110e1e11fc01692b71c9a077400d806b014e03340d081fb03da4bca541c70f15062a3c33686a11515287e38982a7144a19c450f49df8e1e27844f2867113bd4bce7378ec11c9a3b3476580df05b6020407c87fd895614e43fe52f183e60fa2977c71306be0f9a976c04b25d7114c03e52e981c23a32973c7ab0e931d243c1813ca5cb0b5c032871301721dbc3a383e70f520d3c13152e3869e0f9a970c26f25bf0d3c09e52b1a5621e9296ec1511c3d4b6e0ee813ca5b306cc96352d7807201c296ac8750f494b4e43b878aa5a31c5c16752cf8e264a0a95cc8770ed91ff60be878b0f1e1d0c3a4876d0ffa02e4004845e854b1e3c42c87fc854703e403180830e261c4438792b901720a8c1528c1f02f6302c3c485710e7e4b363cc8204a57303e403192b8a597020c16a83f901be080c05c92970f314b260a881caa58f1c4c38892c58112066a949d293034a021c6f852c387d24b0605f8302a57f1c4c95ec1ed07d14aee07c80b925731dac3b6876f0e7e1d0c3a387990f161e04102817d0ade04fa95bc1f324f14ad609e807125671df4958c8750ea54abe1cc92748ef321dc3bc52ad90fa217a917c08b245d4aae195804504754aa63c2822304c64a9e3a587ac909f21e4427529d8f5a02e43a5877284b31c4c388929c84a3094400d8258a54b0d841f352a383a64a8638983e8a53f088c131529d8212067a94dc2f9253302e43e3929790ea1daa94ac0e101714a4e0d081a3034a387c6f8929180a6029a947c9e30e5627924ecc71113ca276c2bb857113b214644ee528d817e0fb2945c06b25130894137528780d6089413852858ada167a941c0bf07d14a06395927f8e6e2b2a93ec01d24f700c412752798e261c4493bc089033d49d638983e6a4e71c4c387869124e3032c1f4525fa4be1f82937c22b045a1b4a3a7c74f10e149b60a5837c8fa721e43e952698db649a2935c6ed0a0149a618a8346a4cf07ec1f45265a46200ca931c3c50252498a3eec87d0fb9498e36a8317073e0d1a930c6430d39497e43e87d0a4bb1b6418b8131068d496e26684eca4b3156c38f486390c61aca413c793102f21b440b47518ea2209c29d47e9905e20dc3f452579026495643e8826a4a703bc18152518a7a1acc415886d10c5493e280924d9026207e43e881e87771c4c1dd47d590da1f52925c4cf0a7949262ad846f0929491e37583d506b1491626584eaa48700640178436a483089c91d523f85f648f63d288750f8d0ef638983c3077948ee38983bca47302fc060858aa46f21643c1523587820c5c1a25233818a03240195231844e08a4369522f895a11fa916c69d245712c40665229820e139a913c5610931489625084c2a44700bc203840902720cec36952218ac2127290fcacb07862fc290ec70f0e26307a90dc06701da01f290cc06708a201f290bc0ef0611485643a880aa427048412080328b1336e429c8dba8b0b16240658584a42309341228032a41f15a4906c3cb0e3d482e2b4871ea41321ac41dc8791075481e2b0871ea40b116429f487b90fa21ea901c1110331136e36686c304de180226cc4d909b600ca900c24913f947fe18983d1075547f62b784cf0a7547ee130838b0539) (ReplayFast.packedGroup 6 0x2d1a414c87910512ebe3f0870f19251f869a186b70d8e1c3c38983e7175e3b945db8313075a1f8443e87d10e6e4d2c1cf873116b60cb411882371af2176c31e8d86a6971c3c9a4c7311b114b9639e8d6a976f1c3c9724baf8e260f9c388870f072e0e2c5e88bd3176e147c2988baf0b0a15dc77d53438e1e4d0c54753478ee602e29a2ce5504b238d29a1c731146d205643c881494e71cbc539534186220cba97fc31107594a8e387871325fe4a8c90e53338e1e1c4c999533f8d2a306a999d2ff17d54c4e032929f1c994bfe38792ff07a20f5c64952ff8e1e2f4c1e98b8aa5cb1cc45e94d878e76361a951c3d516e94a46188832ca47f1cac6484ef19926383639b8d8884b307c412c4dc381121c443898dc29bdb02243888713006e00e46ee8e0d1b87040c0db819c957b0c4c1eb83ac837f039c0df47fd9c9a194472e43fb85d21ff41518f1905d21b1c35f86a10d2a18141fd47fd8e261ff41f445898b123662541c70f09621a9434647fd8ffa1afc38786c9019607dc0fd81ed0d222bd42f9850f25fe1c4456589d7157e2af42bb8ef1052e3c8a4edc0e52619276608192b68ffb0ba43fe8a83257e1c5c38a870f13b64a8406581f303f61a444ec89df82ca072a4ecc9df019602fc0618dc302c237d46f6923f034a39ac6cd8e850be6276414c8e88a47f392c6cc8e5f0be6276414c8e609bdb37546c78deb0be6276414c8dec9beb02fc06192909b871c54388870f13c2029c056801d00ae11fc24a49e193c237d46e181a31b9137d60d481a51be927866fc8e45034e37323fec16d0ff9277e4ab872b12a9276e389839d07cd1ff63fe8019256e1cfc4ef92a3257e1c4c4ed47fd93be4a8c95f87130ffa4adc39f89db87d24c8c4ed82811b6d276e0fd89db13b23b324edc2d700ca1c3c11192e5093e1a4434685e30d2648fc97a47fd93be4afc99192a305ae096c03287110d961c3c364802d004e00bc95080bf019607dc0fd86910d1a11fc2f18693267e07cc053873f02260d0499989db0ff90d061a0824e93b71c4438789db13c24a6422d9312a67f009c01787110e1e032c23f802d05ae096c03286cb0d92061439f8113024a093c99989db13c24a6422d93131d954cf674081d71c794c76188932a9c474c7471181d51c4d4cee0e98e6f03aa075c72682591c5d277e4ef828102da36da33cc0650ee21eac05c867904d5277e78c825b0d8e1afc30289dea65f0ab495cc0b925721eda3dac8750f6949fe93f8afe9ba34cbc6e88dd8a673219c3d45337827a38ba99ac0db01aa363a999c2770502367a997c2bb056e3a3a992c79d25af219c3ab52a580ca0a0496b4a838e264a94151932f264a38b454181d7257e39aa997c0831d554c9606f932f1cd52a0e1518e2d264a018c78c84a505b61c4c541533180c602e494a8142a65f036c0b38da0a64b03cc07c9324a65b038c05c532b865a497c1d6532990fa1f82993c40509394c9695b8e4aa647037c06d8d9aa64332443958c92a63f059c6d1531d83ae07747224dd1856a374298dc8770ec14a6694c82faa55b1acc9568838a633015405352c9a5924c323d3c7a7262f21dc3db4ed59daa1ea298ac06525e94c4e75c8db925ea036c91f53118172024c987c76b10ea1d7a986c0870096029a964c7170e2a0554964530b8e2e1c54025804d039d2bbe3348aeea61312a4786474d81721d343ba53078ede02e2981c0651d6d4bf6256858ea5eb088c1324af58e261b2c35f837d07cd1d0e96c8e7084b3022412c43fb8e1e2bbc57a867115f90a8e1518f190e260fec6ec92bd0e8538a603187488e8f03cc07c92b71c991d0e76080d500fe0b6c3898e6f07ce0fa41b781d303f607cc7178ecd1c5239321fdcf1905460fec96887170e2a1c4c04182e10e864afc1f383e9069e0dbc0e981fb03e6073498182b725fa12ac97a80d5056e1d1c7138e2307f24c1a97ece851cbe4bf4983c1a5128d1d1e03182e1010602e43b787470f02018c982c13d01f2396a981cdcd1b8a37ac6e480df00c64be625592f894432a2c1538a20a60301c4001813c95cf2b9c05c47c981220be43b088770f911d0e78c82a30e26376c95e8742a5f303e43a452f38e8e1e0409e4e3183ca2536031813c8e870b8404187131ce20f9c1f480d306de074c0fd81f31c623b7c7148e4e87f74b4403587170e2a1c4c388870f06be4afc1f6826f0186032c0e981fb03e600c410e8225039a11fc1fd87431ce2393c6ed8e911d823b7c76e81a50a720ae44a6474380c61cfc3fe92f30e860ad415b8dd0a5e70b6c7408de71cba3c6c06f8e29834a12ac95d47fd8e2e1c540e687111bb23a3c7268e6f1d963b3415d81a50a7225321fdc1f701864bcc71742a380d60a8c11287fd05463c6438992cf2542074c0fd81f703e607b41f3834f07f537f694a80b88e931d2405c4c8990ce1e0256ec70f192e323c3388c8887f72b7439f822500aa01ac1388dfd25f238a4980863104a60acc98192f51e2212ac03182db0e7e4c146cd80db07f64a6a982c0df07f24a6a981ce271c6638fc06f83f909562a6a980d2fb25ff39fc1fc8eeaa5fb3a141fc8ef0a5f71c3c51b8a3d0cd228e297cc6c70d7e17ec02a806b25d54bd616d8e331cea394c03180f901be04f497a92958f023b56433876e95bb089402a806b04e237f471492eb0e7e2b746db806305b6)) (q (ReplayFast.packedGroup 6 0x4e4e1738ed2a7230fcc17f538d9df20d4c776538ba7063a3a9bbd377069e032c06380c30e221c3c137803108fe3c329bbc1710f624ddc9c4c6511d914e0e0639288a6ef0d3c063937727064a2474d5383a6fa07a40f981d3010a3bdc73f8ec905be4b7a9bbc0c704de089478c936ba56a3a6c1498f14a603165426252b581961c3c2f9869080174df40f4806d00164ad4973c0d9264639c295ac00b26ee09640f986cb0d7e096c1c081710f6207a40fa81d30196018495a82811dae3b7c7388ec126e621643c1879f27124e3c9bc52b5a6ee074c9c182e3060d283694f8e6e860f018497388350f5a098c00680052569002e9bb81f503a60184183938305c6283400592e7106a1eb494f8ecca5cf01843ad878526012836183938305c64ddc0f481d300c203640688dcd1b8637e473780f525ce4a7a005c30727060b8c9bb81d3019601843878a0d10b21dc43d5826304d2002c9b5538789563c62506c30727064ddc12c81f30d961afc12d8381141a4e249c38a169dab3b5413453878d7e096c0f480cb0d8e1c3c3938e8d0d221a349c2c69b0c012836183937704b207cc36586bf04b60e043888a0ca7074ddc12c81f30d961afc12d838103d207d40e980c300c21c443898ded1cf23bec06c80710ea61d5c3ac887510ce21643be879d271204f40a08bbb01e615cc9c3430782e21ec40f9827b05124e0c18380bf061207a413d828901ba4ddc12c81f30d961afc12d838102e21ec40fa81d3019601849c2937310b24e3c9c8938d27164c64750539183d207d474493891e4a1a6c7914e899d121a6c746538f8e221c4c5dd83d316d94e3603081e9051203740b887b10196074c0fa937704b207cc36586bf04b60e0405f8309270a4dcc42c80c30e2a1c44387865127164c9c78d538ba6ee09640f986cb0d7e096c1c081e90e221c9c5dd8e7f27131e7c3c181d3018601843888713027a0504079856f270f06740d08204a70b1c547378ecd27123b3a183c0bf061207a413d828901ba4ddc12c81f30d961afc12d838103ea01843898b6317224e141ec93871cde0c1c7508ea50e4e1a6c753430783d207d438a8ecd1d9e0c1c9c4c69b1da6167c393859517890c1e0e980cb017e1c3c183868d058a3b4c6ec84ab0e4e01fc05c83df0ee221643f7538785c64ddc0b887b103d207d40e980cb00c21c3c9b988590f061e7c3f783df26f23a14744872726c23a329bcc1d301860184388871326f14e169bb81710f6207a40f981d30196030c03087110e2639e406c8ec526e621643c1879f26f304f410180f326f14dde9bb937ca7073a5477e93819d8a032c05f80c30e2a1c44387830926321a6c77f86511df24c9e23d932708fd4dfe1598302a6fb096471d537786ae4dda9bdc2dd1d894de60d0819ca6ef07cc77b5375894602e29b9c2dd0446020c38787710f5602e413585e30ce64da29b8c0f903ba020c1d3835726df05ec90e8c890f194a8e9518bea8f7b20d43de536d8d361a223f8c70f04461fc41ed83df074e1c9c73093611cc51fc638787ed0fe2219c41a87a90ee609ac9b5c0b90bc612ac9b4c6911e314d969b28e62a6cf11fc74e5365874e3b4a9b1c69b06114d8634d868ca61f4c3c05c535f8eda02e290ac0b9098a48543b5535d9d820e9c76b535b81d20c0a9acd3250405287e1128a1ea6ab08941275353874e05ea9a8c06101a202440399343a5ae1d8a90ec0f902793bc61d382aa96b703bc5ad4dd18e264bc25adc1e924f20084016825901121b2c35f92bf070209c40668e9106112d1e04182aa92532d1c05c47b18f621cac494419b81121c5c38a87110e260c0c05f80e903362be693c810303a124a672d82590fc21b2c35f9351243a1ec49aa87e08f63396c04487e10e2e1adc38886cb0e1e1c4c9a981e9033606c43d88b5b068e0e6c77847b19cb64d4c0f49279005a4b6438789290e26307c9ac825901124d0c3f086cb0d7e0ca46e88af9243a0c4438b86cb0d7e0e0c98e832d079e1f5c1c0885d04b61ec416782e901de0a7406682710612181c748c6850d3937460f49279003200b496c82b3049e37449298e90a6b3396c04493430e2e1adc38886cb0e1e1c4c118935926a607a40cd92d903620d2c9ad8b5b04662be29acc72b268608c472d80890e2e1adc38886cb0e1e1c4c9a881e903364b640d8834b26b208cc9ad8ac795f21cc4563535b8e2e0b429acc70f26af2d6c3988b20a6a34d4c3f08e5b00da4d449aac39d0e1e1cc464853538fc2396c0369351073a1c3c778535184b21b2c35f816f13b20dea3f1c8790fc54d3e03080d903ae080c09e934d99121e729a5c8590f751da640887f30ed14cae3de88350ecd391e723931981d20b14181523f810e03a41629318a43b4afc1bd474d8e9a20426c3c3d326392ede42e87b0975f006402581d103392d1e42c87708fc31f8495193328e9f1d3c40d48e1851a391a3f0c70f0e261f8490e873117d51f8638787e117161f84387871306262ebc5db823107ce23841c18b4726562c825a3c8e10e1e0e7c91f48e19caa1c3c47087170d6e1c4436587131dca2d1c6c38346976f1f8438b86b70d962edc1a587110e1e1c4c1f388e11caa361e090812903392ede5d787e126861adc363870f0e262d1c1f38b211dca3a541d0823718fe176c31e872d191d2d1e9a1870f071e0e1c5ac85310e5e) (q (ReplayFast.packedGroup 6 0x21e678c82671e22002c72d88791d9122d62ca857a90f31eec0f58e7f04ce1eec0f587150b3e07dc3898ef70e4e0e9c3f8c59518251fb694e82648f77000471d47a581961c3c9b04679894202e2133c00103f238ea000c6cb0d7e04ec1338eb710f228341e78357070219e400087a506ae0b8c1e7813b0016074c03081fd0f7648749548ecc8f7703e41ab82e3019601843878e4b074e1eac13485e30d223b4c3938b908f57074c3d687a9106a219c3c287ed02860f7c2bb83408f4b0d5c33c87ab00030b8c00581d301961c3c97393130f5a1e943d4883510ea219c3b9875b0f8e1fb41ef87271cc61a3434980011c9e036c17f400181961c3c346800b03a6018434d8e6101ba128c22480b9000201d233cc35705c6002c0e980cb00c20a04144867925ce393c06e88b50fe2393233cc35705c6074c06580610e1e1c4c04087bb01ba39bc11183a716f20f6c3f687ef10ce21643d4867904d637e474647bb86ae07bc3dd8e4b06822e440ba857112c6083c5c24e4b8e221c4c7258b6c941b283477b4f2381963a96387868d0d221b1c35f93849d130b5c065870f0d221a342f1869304ca48f417f4a0d84ce4be47918eb700164afc7228a0d0016391404081d3017e018414082891ce239bc744927490f3099c0058ea525f221e472a92bf1c894be60f781fb1cf121e60408ea51d6e099c0e980bf00c21c4c7918879050209ec144935d257e0f9c7388e6f1d130d3c18480dd05ba4be4744535d83a602fc0308e471dae3a5477e830306124c6434d938105663b146ee8eff05ba0344255932e90f33a945068ef690c321e443086b2941b3adc1338713257e0f9c1a78a0d05ba39ba506c06103a628343d688350f0a4872791cefb257e3a12752ceb704ce04ec00586cb0d7e0f3c1ab83811d4a4b9c3d587bb0e26285c501c3d314051eee04082e303a602fc030828104f60a2476f8ea11e460c0c18493190d360acc7668deb1e4a088c1d380d1094a4ae415547ab81020d5c17181d3017e01840f7921d0f0621643d587bb141a0a047388e6f06064c9e11183a7260b0acc15552e79cbe07bc7224ea586ae3a941e7813b001615b40fe938f1c960f4c0ba820d12e5392e3898b790ae208445b74ded8e221c4c9c783d107aa30421a0c7110e262e0c63783d717c5099e389826725c60d0257ac06104f600ec038426795ea392c6f682671d4b002c72d426781f24d3c0d082669c972bd40058ded03a601847258eb3243a1e0443387ed1d560b7c700c3a707b52bd60ff813b001607f47008e4b1d660d4c7588af50016392c06c81d300c23a941d38eaa9d4b03e40408dfd02f537b63898341069e0f9c7008dec9c8f088c7624e0186ae3bda6fec7110f1a1e2c43388770f021e6c09f820509fa16442c24ded8e260d041a783e703fe002c38b87151d660d4c1e883d51d62277c0058e4b0e2625fc57ac1a302ca38021a0c3411d6e099e06c800b03a6032c05f80c30e2a1c443878af50ce6099c72787b11c9a0b7418382890612398434d8e63264e1ff2133c1d30ce6099c76d467381b20a0416b830684cf01840e9921d0f0621643d5877d10ea1d4c3af8af501b2032c3878ded0ce60c1c13380709bf3178c348467381b202fc030828906060c241598df90ce60b94769869b1d9d37e604080051bb2069404846738ee202040e980b90f56032c388870f0e2609ac2f186911da619cc33c8d4d183e05d44e84ded80c2074c90e878310b21eec04080d9019602fc11182dd06060acc9b982ac95eb03640e980bf00c22bd4040921d0efa1e0c43a88590ea61dc43d587bb1bda0a0413d82891db60c0c184931905663a3c752822305ba1a6c15680b904d619cc753434183fe002c38b8715039a3adc57a80810e2e1c540ff800b039a01840e98af5243a1df443a87530f0621643d58ded04f60a043c088670f1a03e40d0834102fa05ec29c8df91dbe07ec9ae4df9a6323a8474781fb26e23a526f6c0d903a6032c030870f060e01c416e826785ca001413385e30d223b4a57ac0d90016074c57a830705ba393257ac00b050209ec6f643418016074c030834110b21e0c98243418e2e1c540ff800b039a068406c813b03a601843ac8af500e20a0413d8ded068203e49b74ded9c8e393a57ac7ab0e2e1c540ff800b039a032c06187110e1e00f457a847b091e3c0a57ac03b000a3a746f6828115e937b606c81d301960184387830704ce0b942f1936886831c5c38a800b039a072c0308071050209ec1a08e9d15eb4c6476e434180a6032c06187110e1e11ec23f8e9b014a00c498c834115ea4d72005d3771bda128c0054ded81063b22005cec901ba002c9be81f303a601846fc80031bda04f416f8dfc9bf30374005937d03e6074c06180610e221c4c6fc819d01e604f43c188590ee24e5a6fcc1e900da4de497381f326f24e6c0d0937700164df40b887b103d2074c03080b90ed61dbc3b88df910ea219c42c93990f321e043f782b7054e05047388ed7040a15cc1f0539b85be0b5476b5379834207cc0e98061273603749cb8df980164df40f481d300c21dac3b7887510ce1e643c0813d01ea37e49bc873d040937e66e68dc31bf14e6e0d081e927320acc0cd539981a207cc0e9806101221d8443b876d272f02e49cac2df1ded4dde0fa8f10801707d4788937700163ada9bbc4a326ed) (ReplayFast.packedGroup 6 0xf7629c8f0c86cb3bdc74d8edb056a0fea05bc539016d05e600092a0816f000438983e91df101e61d38ec880171dbc96b8074800303740058e5b00161cfc0e98061016e00040f581ed03de381470480b90eda21dc3c58e3b1d923bdc07c83a70305000600083dd00f22884764800103f638140bc800b0e7e074c03080b90eda21dc3db87a480f300040fd8e051d920f7477b83a700f1000605b800b0e7e074c030871306ca1dd470281f71e320b847178747000205f43c688670f0231aa000c0010eea0d947028f1905c239bc0fb8e2f02f24bbc76181d300c21c4c0d081a51bb248fc747803b051e01c43a988750efa31aa3bac365000205e470480b700161cfc0e9806101721db443b878b0eea4bbc0fb887902fa03e471d4879834205e4005873f03a639fc71d8eeb034a378c91f8c691d351dd63b8885910661db443b87b70f161cfc0e9877502fe21e445ac3a71ded21e63b8885910663b147378ecd116a3b4a3bac1d30eea1e9677b83a711c11dd63888ec51cde3b3476987270af6080463743659c12002c39f81d300c21e9443c881103ee1fcc70281738eea02e205bc00b00021cfc0e980cb018e030c03080b703da07bc77b8e051c1202e43b888590fde05cc1b243db874e1c3c38983da95cf38fc29c8e3c86cb3b241d387110e1e3c6478885390e4e3c341f0847f069e0d920b9c00b00021cfc06580b703da38140e9806103de382405c876b10ea202c06187110e1e1a3495a86931e2a3c44224853909822b9c78640b782e602dc1eec1f903f6002c39f81d300c239fc71d83dd01f237f2702d3951d910f7671d8ec91dee03e49a940b782ea0f7405b80791443129478c4079834205e400580010e7e018495a8f151cfe3b2422481a511c2378c3dc923f10ce4dac03c43dd82e607e40fd83dd144237d633b8e04944305d40bc800b0e7e074c03080b90eda21dc3db8ec911c3068473f81a3034a384c6f1923f1bea288474d43dd834205e400580010e7e074c73f8e3b1d923bdc0d282df1bc648fc9b592df1d3505ce005873f03a601843898ec91c120f740fe88791e320b8405c876f10ce1e040b98c6b1c7d05ce0b98ec907ba21e478c82e11c12002c39f81d31cfe4aec71d41739e22002c39f8e0903a6018476483dd10f23c6417080b90ede219c3c0817302ea074c38a87131c7623842b785770b3e304a43cc001001607f49778e0900c24ad43d28f151dd6203c14d8867089201e63ab807887bb3824764800b0e7e074c03081f71dee0e9c16f80b907ba1db443b878b0f6e21e2704c4a31e210f7676481f71dee0b7c005873f03a6018405c876b0ee221d442c880b0fde1e947888ef705be0e9c78c872707ba39fc0d183f102b6054c70447a58002032c387868d256a1a4c7888e7f0f4a3c52702cec505c23bfa635d2e3243931a614792de916b1c9c45a487990f205ea573c48108f52a6e73781a31c0921e600682ab056621e2510c22126092386030813e90f34b040bc47fd8f621ff4731467785be4e4a337c34f04dd19ae2ca921487eb4b5c407417982f23b6a1edc6510e46307a007c2df074e003c008818308ba0ac21b2c03104dd05e600080cb0e1e05e443c868c82f300041518ef707ea05e400587131e320d941ed8e451cde0e9c3358bf087b707bc0bc800105461eec1fa8f1900161cfc0e9806101721dac3b8887510b21f1c3f786770e4e4b9c76683a707b60d3c9c1866f1d4119de00580010e7e0a8c3dd81d300c202e43b888590fde0fd41ef834f07ba1dac43a875303d63c6433b938b00760a3403846778016000439f81d3074e1ec4153938311c22a6a337c28d056a0be21fac00105460fd477b466b8e4e3c440f78e7e86cb39fc25581ef1e2105e600080cb0e1e393c34682a302f20fcc77b41799c9e0004065870f0d1a0a8c0bc86770f760d9478c800b00021cfc0e980cb018e030c03087110e1e19ac94d828d0cde09bc9c593330062089432893668cdf002c39f81d300c219ac05c877110b21fbc3b588750f321c44387834f07be0f6c3348e5b18d205d410143658016000439f81d300c2395477f866b01724a6c3b7828d052a0d92335c70f0cd619bc649467781961c3c34682f505e619dc97d8efe8cef0bcc17a871314320bcc17a80cb0e1e1a3400592fb26c905e600080cb0e1e393c34682a300161c4438986771442325c6358bed191e0a9c7698e4d1d8a1c9c0bc817507ae3b340fc934f1c5d2886387871307e60bc45108ec48cef0004065870f1c9e1a3415187bb0016074c0308e350e7e1c3c3898ae7192e2fb4647867726ca3bfa71ac3f31dfe12941fc83f300163954000873f03a6018494c80b9051a1dbc1b2ce9506ca219c9c18e350f020d3c90e4e4f9c9e1a82791d3091e313986030803b051a01c43ab88670f960bec9c882b51d89393e43c80009c971dac05c4e4787e60e9c5564879a56a1a921b2ce951dca0d949c147bba7360b64762400180023ada3d2c59508921312000c7bb03d639fc06c87a5000221e40308f231db60fcc74482231d911e9614088791e463b6a133c3a7180d000672580cb0e1e21e434885e30f7607ac0fb82670002074c03093451cf2391c77d808101b2128c3f6828105123b5c3d28efc9c971eec0fb8e4b05c64dea725c7bb03ee3acc16f8eaa941b283417282e71d65283675f82e31dfd)))) (q (q (ReplayFast.packedGroup 6 0x396c04492c7033e1a64081834091c30374752845d801e12c417f849f0192031476482df0106018405c876f10ce1e0422e87c7801e000403087110e26396c12c819f1c7600b407992e088bb3b2404182df001e12c417f849f00c202e43b688770e8212bc0628083001e1ec400080610e221c4c72d8eb71e1a067c111845d01e6040c00980391c250d0607480ef03a10bfe0f181e71c7e096472f400f81ba003a07ec3f317c502de6f68340801f003c07e849f0eae05e476d80b70e221c4c75b8ef70502242476442a3874e0d5c5b640fd801e03f417f82a311c23c6217fce051dee003c07e86a1016e1c443898f191d921a541d38c0c81ff1c4434a87271aa103f60bc800f016e1c4438980fd2552379a07ed2b51dee3814332800f016e020403087110e1e1c4c16c80b90eda21dc3c582ff0d4a181c76483a7181630440c1800d01fe03f43e38c090b521b9c72ac5e71c47218442347c79caa3ada17fce0505fe1c3c34642ff816e0204030870f09624a8475b8ef705c60a0405c876b0ede21d443387c70f52388c2f186890d260bfc6f6834f253e3b22711ceb700c24bd47644e05801e3b6a484c3a71439003e000800f093e1c442508e090b163a5478642678e221c4c1d387271821003e007800104ce077c71192bf1ded099e0bc929b001e02040308e0501721dac43a880b04ce242477b80b700021c4438787131e22162c78c8e951d920e9c6058a838ca23c32484ca831e21099e04080611c0a02e43b58875101624241338ef692134a6c007806b016e000438887131cc23bdc7648595074e39fc463929c84cf4a6c007806b016e05c400087110e26099c07780cd118e2424393936484cf1dc442c88330ada02dc388871304ce1c9c608857b074e165473748fb890a23ea971c56d055219aa94dc0010e260fa494d52bba69a0822600c7110e263044603857318014a6e94d92b583be3bda94dcef7256a37d4040806101721dc442c8833016e1c4438787131e324a6c76483a71816194478884ad1e194ad605b87110e264aa62588ef71d921fec78852a183be078477d42a98e2a07fc2ca859f05510f6673c82df1cdd0aa6388870f0e26301c6a08d3d05520f64762400f80021c4c1f4800e9dab3b5405c4de385ba4a7a3fdc3a70e4a3042007c00f1ded01e643b87fa801f003c24f84a51d4a3c62007c00f00f23a9450687110002163c27e8eb707c2142c71d447b811611ea03cc00f0962283475b808103be018405c876d10ee1fec3db84ad016e391c7868de32712118a007cef7001e02dc7528078a53b03bc0664f0386020332007cef7016e01840078f02a5371c9c2c9857a9e0702dc03cc7110e263c4478c872700f23042007c1df093e02042578f0d1d6e0b8c05c876d10ee1e2c3db87fb1bc6003c22f4de385c6030406280810902120c2428f031bc6015c76493270155003e0078ec884cf1c542cf80b70e221c4c7928e8d1da61654133529585c63aaa54dc0c90d961afc54d814d02b60de254dc1df010203cc080818302fa0e9c54d48e18d421b1c35f870f1d6e3b6c30282810d2a238293ac0b9252a04fa6f3c70f1bcd48f62c592158a32163a711c1710e2607547118e791dff0dbc1f64e4f8e221c3c545c08b08fd23865428a8b0ce22a4a05bc0b711c128863288b74816f037405b469980d6033205bc0b700021c4472784ad0b163bfc34c8e950eaf1c3c2528de71e311a6604587110e1e02dc256847f080a3c0c000858b0b2211ec2408eb714423a9476d8281007a018422280750eae219c4078699098d3bfe38880b70002393c256858b0b22022c387847f080a11ec2408ec905be077c040806101721dac43a880b1e063a6e22284be9d2b022c388870f08fe1014012847b019a03a49104e4f9e1a12847274e6387e62faa727cec91c9e0f6c7864e4f9d920b7c04081df00c202e43b58875101602dc7238f191506393c7864a838e2200042c585910e1e1a4473085f315053986387868d0d261a6c26284491e29393e05b8ec905be02040ef806101721db443b87b7074e3adc11182b108b2393a72ac0610bc61fb41408eda87c3077c04083e09c9f018405c876b10ea202c38880011c8e162c2c8870f244a1a4c3468f189c8f12c478c4e3581820c0a6fec5910989379e34686910be61a92635c281060f0d5c183487985b20b8c756477389623a921f0c0f906ae4cc205bcf11016e3b2443c88e103c202041d380dd05be0f8478c87270e261a8461186951db50f869c3806101721dcc41a885b0ee221643f7806b1e321c9c1f0834f18d601ac38b867f0d260c24074928905a20c12635c5e304e931a6060830890f321e4470c0010e260fa477b4879816e3b240f08081074e0b7c78c80dd0e4e4e1c03080b90ee221643f783e10e4e1c4c35f86c70c0a30643898eb704c228923f8c03701291df638a87130b3e1fc474040b7816e3c421eec0db01a2376a005c00b01710d9640584c0816f0f7400087150e221c3c3be88790d1a1a4405b808b08f611fc0188025003a1014066849d013e03a4352863104a60d9205bc3dd016d21e629c84af1e191df6000871307d23b121eec3cf00021c54388870f1d920b7c1ee808b095e11ec23f868d0d2200c4012801d080a1a4c066849d019e039c04f80e90d4a18c41298e9b1cfe398476d47759bce0b3c3a3c2b71c8d) (ReplayFast.packedGroup 6 0x2a6c0d0817f02f603e45734a9d894202e40718a9c953703949644a838e2a167c3888ec11cde3b341f985390b2a319a4b0c71701fe1c5438886cb0d7e12640e689610962163c2858909870224224b0c717059e1c5438887130b3e2a0c1d389610a7225e45fb8c0717c62ac404782011b992a0e38a859f1d8237647378ecd090a0fcc2ca8c3e944321e40ef8081000236846d18da700ca038c25083a7044602e43b6877110ee21643c587b70fde0aac15982b7056a363c6cf808700aa28840df80e71b26029c07b81a102f528861d381df00021c446cd88fb07e612c42c78e0106ae142c6cb40ff81fe396a4cfcef90e2e1c543878ddd0932073424281a5133d099e0008dbf0b1236ec1338da28eaf14e43ab47ad8e4e16546a043dd86ae03e417180650e221c4c1d3822316da2de4135857707ba1eb24b3c1ef017e031c00087111b4639bc7558e2f0096128407083e109fa1614297807c92131c5c38a8713093207344b383a70fda28841ab8e6b12123752510c7131c4e24246e249679cde3aac6ec8e2f090a06941ab896692c31c4c6f58e8512130694242897691f71c542cf80010e221c4c2c48dbb1b3622d62ca8c068fdb1c44387871316ea2db422c8b6681ff03fc77b416182c2072a3ddc27d0fd903fe78680ff01963a9435f86cb0f760e0478c88fb116a0f6c75548fb8e1e1c4c76483a714411eee07f80cb1d4a07ac0fc87bb1d911ff6987809481ff03fc95a8e5a87bb20d43c2814281ff3bdc7868ec907ba396c36586bf01fe0e043fe48e192c20f544ba47fd874e1ff43878713116a3afc45fc651254522d61ab8e3a91670f6c75f47fd8e1e1c4c5ba87fb8ca23c621eece5b01fe0f747644773874e22cc46983d5117d0f7636586bf070205e439f877305463bdc3b98ea5074e05a41ee47b19c5a0d4471943dd8d921afc28793030e2a167c3d883dd1e191ec6388871316da300475d83571c7d0f7624f853915ce3aec74280f906ae2ba2151c6cb0d7e0e0400087110e2636846cb8daf0b120a8a07fc3dd01fe396c3d887fa8eaf1c543ab47fb8af2055477b8f0d0e221eec285858e8f770e9c38787130f76194460f87271e211eee38a8f250a721d5e2cf87568f6315e40aa8f0d01fe1cfc1ee857902f23bdc1d3930307b6127c0608ebf1d1a088c07080b90eda21dc3c587b705560acc949817b01ee4b723abc7110e260e9c1338c070b2a3a322bcc0011b6d03fe75280ff000215e40aa8d988af312c407f80010eae15e40aa8dba8eaf00040aa8db88af303fc1ee81550a72000438887130ff636ba07fc1790af2391407080ff1d4915e675283dd02f212c407f866f0cf215e40708e848cf30384740466f81c239e22bcc5390e221c4c3fd447f800203846cd43dd800205646d1417982f20b7c16e8eb282f34a5476240ffa60612c424f873f017205e407f43419d720d4477641799cb6127c98180b90eda21dc3db878b0962030418182b3116a0aac006822303063ae429c8eba81ff1dc442c88330eda21dc3c5849f1d8a3b2c7268ecd1cde14e42ca857909fa2a6a000c17900023bda007c4b11bcd00061a0800f00021c441ee866f08ba1d5c33c870f0e22022c007800100c21afc38986c91e323b6c72d8ec901b609640cf8083005e11fc23e849f095a120405c86a11e22143c3b5869501fe1c9c43a8d37101615bc2614757895e379a337c71107ba003c000866f0cf30bfc256858f0a162a0a337c34110f2003c76d8e5b1d6e036c12c8c0c87bb003c3d887bb0ffa096447087bb11f61ff43888713011200040cf80f3005a0d041ee82590cee01843378e3d1d96020c33c80b9093e1d5a33cc06b00c23022337c7bb11f61ff43888713011200040cf80f3005a0d041ee82590cee01840428679001e1ec403580610ede219c3c08f190ca219bc99b48fb91f6096448481e31c7524261a087bb141a23ec1ee82591212302c76d49098f76283447d89091e311f1e3e38e408f770d043dd8de706821eec47d825907ba21e476d8eb7150630366358e3a98173ae46358e3c9507003c000871103c6076417f8e270e87166c2c543dd8002036406d874307b91eee1a0800f000201843888713018a032424f84b101ba0bfc47d8259033e00b4079810308ba3b6c7868e3b1c26021405c876b0ede21d443387530f024a9409e866f1d6d11769cd87bb1d810d0677b845d00020d0447d49098e221c4c0448001033e03cc12c800f0f62018404284a90ca23aac7178357027a1e0c42c8771017203640688e6f25b237621a0c7170e2a1c4438983408ffb003c3fe445d893e0324062845d001e000403087110e26037454182ff121219dc47d8259033e00b40798ec91c76020c05c8c0984de1dbc1a792f29213003c54182ff08ba28344844a83801e1ec472384ad15063b22484c0dd093e031400080610e221c4c47d8259033e03cc7648eb71c76020c1ab874891f7003c72d48e183c6390471e87c78ca238ba22ecef70f8e117400788e11d4a1c3c346800f00021a6472d80ef0602066a470c7150e220224043808b1b92126447d8e5c8f8f003c25882ff093e032406280dd0002018438887131d92396c04182df04b2067c05c8e3b01e61dbc4338781027a1f1c1ab8eb688bb117477b434181124b1c0cf802102060d04066445d81ba117400780010e2e1c54388871311c2)) (q (ReplayFast.packedGroup 6 0x3b7c74283f3116506fe38a87110e1e1c4c026804b261601444f0849b12f225ec22c8976830703fc0bf871701fa1cfc03587150e1e379c06280c109621624134804b03061a24352807d04e2114411284951251060e10381df00d617cc0c1844100f9060e2508f111cfe3c5429c80e30d2e4b8a07ec0011b4e03f400783dc82ff060c77c80ff1d8a05fc78c8651000236bc0768e7900d606fc4cf92ed0d39060e786817f03060aa41ed92e885530384737418381fe1cfc0bf818303be37d476483a7037e1a74154870f0e263c8c05c87fb11950aa61d380ed00d61db443b87b706060acc1578ef1043a08841388a9b009e194475341bf81da0c220c1c0011b7e0f6c6d1417f9dee3c3407f870f02fe12c4346873f0af203b41818ec9074e06fc0c180e11cfd060e15981831cfd06fe258871300c6220471d81f90d31060e1d382df0942077c34981bf01721dac3b6887510ee202c3c587b7055e3bc4006818302f61164100922484cf038406b8dcc837f39fc16f80ed03be01ac05c876b0eda1dc443a887710b21e643db87ef1c020d3c13780290d321e94101417f9dee05fc76583a7000236e478d8e810e2a1c4435f87130d92167c3be8595180e15dc60181590a1d05fe95080ff0e7e05fc13380ed061201ac0df869d009e089454d8270837f0aa474280e109421c542cf86770e1e1c4c0df82a91e4a3b341d386510442232c95c82b085531c542cf87110a721d5c76987ad1cdd05fe950873f0d6e1c4435f871302fe03b41038e0905520c0c18482b30d3605b438683d901c239bc7428e75074e14e46078be3072e28721ecc0b90eda21dc3db878b1e2214e476483a71de200340c142a985be0f6476685390551081e38a859f0e263b247888e7f074e165446441bf8e221c4c7478ea11cce0e9c29c88b482ff00046d183a711f503fe72d80ff1ded0556033804f00f903fe04080ff0002077c43c817f040e06fc6dc8eb91dba3c7c03284a501c602e43b788670f0205540b38e3d06824872155cbed192e0f5c5c642a38fda0f4c5d241bf81fe05fc10381bf0d961afc15182ab06f222fc3a38eaa917f1c3c38983a7117d1d1e3a38ec285571a8448481bf90f2077c0408ee11d7e019425080e301721db443b878b0f6e00046df80eb03be0204769936504460aac15982b71be24c340df81a116da387a484c16700021c3c3898da3074e194499f474787de0d443a348b38e221c3c3898be317d614e43288f24840f03fc0bf82071dba3a041f98f1f0e1e1c4c76583a717d62fc433486a117d91d1e3918b90840f03fc0bf887903be020436386bf05460f7410386a1260618143a383a716ea1db443b87b71212088c459490981ca012c04387150e260aac15882b30ca202ac746849507e648645f686971e4d1d1e7698e6f07e61a5456e420781fe05fc38b82a30e2a1c4c16781cd040e1d1c07f817f0e2e0a8c38a81cd040e088c032887903be020448488770eda2a72484c3a701021edc1ed82ab056e37c2103c8791d5639bc6ec806507e6069410387ab8e5e265a1eec0010e1e1c4c6df8da31b3619441d38e6285473b041ed8ee084d31c5438887131ce23b7c29c859f0b2a319c60383d31a8105fe0ef80ff0d961afc387817f01961a442f182691d723b2c15181eb03de0e0471e83dd1e350a8e765822300ca3b740008db90e1e032c3468691017e031c74083f301be1dd47448ae905063c72134c70f02fe032c3468691017e031c07f86cb0d7e24240f581ef070225841348ab1054509a60f781eb0bc602fc06388790002368c7608eab1d9a38bc57480650a7203e41ab8ecf1bda1eac141826892c303fc4c4896105452426387817f01961a3434880bf018e03fc36586bf15ce07e41c0890912ce0e9c55880010e2636846d38d9b1b2e0fcc1ab8b6295d3012c54d496783f221e44b349098d961afc0bf80c7017e032c38786910d1a2b9c0fc89088e8f39ac3a38dd495cf03fc07e85891563012c3528a9b8c7201f20bfc0ff00021b2c35f871302fe36e476e8ecb074e2a6c0b383791dda0d041f78b62955f038c9ba4a9b9d960e9c76e87111d020fcc54d8a218e221c4c5f18bf11e3615dc2b88be10a322f923bacecb1dba1c5c389877493133b3429c8ae700024c7a494c2cb0155081e0ef80810e221c3c7608dd91cde069406a83f3040e26444c4879f08b624a23a1c7710171162638b87150e260b3c0e68589074e1d0c51085391d0a1d1c6f54a218e221c4c5f18ab107e60adc6e647438e221c4c7388ddb1dbe069429c89788b131c447608dd91cde3b340d283f30a72262207ec0010e221c4c6d18da71b3616241d380fc82ff03fc3888a2102fe2abc3a18ae91d752abe0bf8eab074e03fc75687110e2639ac1f98be30a722a6c75d417f81fe2884388817f155e1d0e258874296eb12849964aaf80ca21e40ef8961155e0e9c1118ae9094203ac0408edf01c602e43b688770f161edc15582b3261a06fc0d08e1916db03dc0bd4aaf95d23b324b0c7170e2a0b3c24c8961074e2abc6f58ae98a72059c573c6cb0d7e0de405b4aaf8e221c4c2428aaf17ee0adc29c8ede92c31c4436586bf0e2637647668539090a2fdc67183d702ce0de45ce417f81fe288443c871112c205fc54dc4b1247905fe072806503be020454183a704462a743b688770f161edc15582b3261a) (q (ReplayFast.packedGroup 6 0x15520bcc45702f10bfe0ef82fe8eeb1b6c91a4771809e486a3b7c0011b7d1db60008db88ed700046d94761800236aa3abc0011b4d1d1e0008da28e7f00046d046b78002367a33cc0011b3519de0008d968cdf00046c745898002366222ec0011b5d116e0008dbc86cb07541ff836487df4d6403843dd810203dc0d1817a87b716e4019436581b6068c9ac92a486834a44185c2bf05531f5c151c85d0f85072606d92a4838f072438e81c6833f020c0ef83a7033e05ea135d34d040509a60ef806506ae4872133c5d70871081e55784a30b2a1dac43a87991016082417a84c2833f067c15841b18b16163426e8552833f4d2c3c74179801e1c4c1f38713001e1afc365826b06fa05860fb83e881731d7c05bc8750f11003e00087170d6e1b2c35f8713001e05c412c816101720dec3f080b71b723be476e8eed1c7a4e3403383ef16c6067c76582a702f20b3c1658dc300960394112834704e601f45028255052e18d478e419f8d961afc007825901720dec0b080b71c7a3b7477c8eed07de06c475c40b7816e3bda0bcc713154a2a8c1e98aaa816f003c12c80b9016e07a436586bf06f605e438887130112067c01082a282f3003c0b886cb0d7e096405c837b0fc202dc0f492d90e2a099c24c8268816f003c0b080b902f202dc36586bf04b20dec0b880890e221c4c9a28e791dca3b5c03181d707f206c475982a91d8a49e40ce81f50342382496541b186aa09fc5024179801e058405c80b703620d9403381710d961afc12c837b0fc21c5c04487150e221c4c10382a924f2067405f826f044a0b2c05581788553019c151c02d04dd06c6007836500ce1c5415180bf03610a8e007836500ce022438b87150e221c4c963819f0206074407281b180fa113c24a40b7800236bc6d382d9016d02e60b0800f000202e40b38db91b5e02140f492c70362068496c82590002369c6cb93351b1e364c16c806303c600fc09e80910ec221dc3b68b74827b000415b8da28173000415480010546058422e800f02da02de04282590002369c9918d971b36018c0f183f30616364c07a834103ea36ec25380b90ed61dbc43a88670f321e04104813d027e0d3c2b780b68683000412c8d9700c6021438892c70342080c3ce879f10ce21643c08771027e02e427e849f094e163c6dd430b8002368c6d387171b86040c6c782cf24f20adc0fa8acb0e4a36ea151c16d1b71066e07a813c82c30584035800f011200043888713033607a4077819f005a0064137827116b60c2454d8db683373bdc0b0806b001e096404487170e221b2c35f871304d60dec0cd928904de0b44016819d014a3c340b887e104d24df41a98eea82ff00bc21e4161801e05840f480ef25b205c412c86cb0d7e0e043f080010e2a05fc9a28daf1df23acc6ee8ec50ca2059c78c8ee506aa0c2424c869b090a3bf41438a0682ff07a496c81710fc209640bf826702e21f8438a84991e1a09a61a080b684cf0a8c3d8417f82ce02dc00087151b4236e46cb835708b212641334161801e05fc0b08ef882f3058c0e84161810a39e40b8934503ae3acc12c82690d961afc1c087e102f23b143288f190cde128405c876f10ce1e043d4830b1dca0d540b0430b80020aa60b68dae840f081c05b417f801e096436586bf070215e40bf8a0d02e21f8415483db0d3a0c2a1edc06701da4bac1b2c04d07b50c2e076806704b21c5c18582d11b86012c03e853306c90aa62bc80ed02e21f8412c8715009e0c2434e9219092a0aa478643db81121c5c38a87110e262eba154c0b70f8e1164154826686cb09a402583db06ca3ae499e8ecb0cf23c7c74e8f1d0446020c25285e50f750d9613480850f8e12840f183dd0ca2387c97480f506c90f760f18eab1cde3b4c7478ecf06ae03842f2827d1da90f6e076806700fa1adc36386bf08a218142ef864487b318fc34e436584d202143e384a101721dbc4338781027a0aa61ab8eab0ca23afa103c45906ca0a8c133417f801e096436586bf070215e4076806704d205c43f087170e2a1b1c364817902fe020c103822f04d60c0c05b82d1009601f422782a9081e125417f8ea52466127c0798e3b054604f43c188590ee202e433c834188b2099a151c35306ae3ac2133c2a316f9081e00782590d961afc1c0857901da05e40bf808302e21f8438a804f24361104135830926321a4c34d8499040e3ae47408eed1e3a0d041f882871409081e13380b704d2116c22c836503c6081a1b2ce2d1c4e38cc1f8835116f909ae0b6857884d3018c0328e2c840f02e43b5887506c905fe12c8ecb1d5639bc99d8e2f010a01941ab84a101c202e43b788670f021ea40b0c13d00ca1c3c079800d24f209ac0658df8801f396c00781690af103fe38785f326d9003e0078ef901fe3b140bf82071e32194473c8ed7000236bc38b87150e221c3c38986a10d2a323c60d8d4907f205d477281611399081e73c87150e22379c258859f1df614e42ca80fd9a821cc4633400f82fe03fc03580010e1e1c4c07e8db91dba3a04765877507e60e9c02580e517e22fac510800f1e3e19a43388bed17d22a6c34f41bf828e044a0c1c22504a503f607f817f01fa060c13483a7037e081c1ec8711017e030491e43d9840e01ac03e82a98e2214bc28e858484d31a847608ed31cde0fcc34a8723192d081e5418757074e) (ReplayFast.packedGroup 6 0x3f5a761c7e30fbd3ade75b90c69d831fb42764ebf8116022426e85529d7700dc03993430fe13ae639b872b11d9233e39988ce9d6f40cc0d48fcc9d67068c0d28fb894bb015c0554a4f94ba293c20c8a409d631a9c35685009d5b021425387f89d570b8c0f393069d4f04b41a64ea581de3a860f680cc9d3b03bc0f780cc9d37444c8e081ed07d93a3e7478f93050a45da74ad013007e419a747c29704fe0a547c34e818e663a02746ce851d1a1cb43988c949d1b362c39d8c989d13346c3988c569d0b1ccc3958e818e6e325a6d5c4dd1b5539e62d285cc9ceb0334738c089247539be24284831f75364e15b809126562d1a0bbd2f70eca024a008c1dd01f205ea004c4a90ca20b8406b848501261d7c3da87f508c2118c00480111b2605dc1584e6b821e49da733c7410ea9398e03192749cc30adc1118b469cbf01740194e5d84420ae45a34e5b8b6a393637d86d29c97027c1674e47818209c400d807c9c8b07c4084814c9c830c541e483469c7f03a40554e3d8ad202940e84e3b8b461722719c4cb09d938be41d85c89c5b04a41a34e278abe1c7a711c6f70c7a1c3270fc4dd0a9d386608181969c27171c702c7fb10a110fe388871e886b10d400e843e9c03015c2478df9880a10da6f8c63d1b3d37b63ed832c9bd71b3c2ef4de38c7a17626eec7bb0915376e18b923a9bb3205441d85c70d5a13aa6eac4d709f53736124834a9b9318fc2ec4dc582961bf42874dc3902e13aa6dfc6cd0bb6176402e8407086d36f618a83489b771eb43df4db9885e177a6dbc5ad0cb936ce2ad846f0a9936be2ae8dab831e153a6d3c5b10065368e2d885af0065085e1e1871e841f085c10780cc9b431e540d6c1170359367e2d685da9b370c441d74d998b4a19626cbc4cd0a7d364e04284a90ff1363e00c824e9a931c7424a4d378ab6154a671ce230bd1080e10188810121323e02b80a898d711ec54584052441307e63581dd183d31ae635908303ca43aa635c1e303be079c8434c1f83c2077c85a4c1b807e018c0698c0d03363046152875e981b06a40484c0b8db61b5c12a4c098b661972603c56303a1300e02580a8980307c408481968a8f151c3be4bf786a625325f1c091110208125d7c10f062e065a5cec0ed16f3014490c4b7583c60d5c4a64b6d89ba155c2be854c96b7142c0a64ae981ae010c244809495cf065c96281110a992b76027845300f9278616e8223074e0d5c4f043db8b760f6a558c4a323dd2abe13d8788953b159c38f4a9b858e1c7a541c561092928862048436943b2014506c82b0a75278641b82b0939b133429d499f87e20fba131c21f15ea4ac41314989862a0d12154c2a9057925ee9a1809292f31d743d284c492ef0a9496649678b5a1762484c3e907d60f144844961874e077c0bd492987d6242618e923a91f707ec91548cb8d1e1a34464c5b30cc522fe34180cc916b017421b48b3840a024c440d31b0f3521f6022832b023121e6204843a90ef0dcc1b586d290eb16b4331486da64a0812433c31107552196244809290c700c412a485f817e0faa42ec6d50e3d216e3fc92cc90b349041274857834204e21bfc2b306fd01d696b807490a71d143e84837906e1ee2426c05501ce0b24424c1c1014d21162eb843a907f1fbc359483d81f207543b1875f191202dc4a6817b069e0e8c1f242f985f61cec17c44098812101c36947c980e24acc3c1404181aa010415d87c8906f4ce43c4437f8342029a1bbc3770d8a0dfa103c0e3040d1f2603f87c88ffb01fc3fe483580b6488a419c1d725bd20be0969212833f0b7c0cf482581063bc240dc0dd1d352046251930087c30b8c1f0480780fe4d420cdc1d7033519ce0eb86728fe301fc3f8407580c201d2038c06100e101de030807680e70184039417b810205ea131c06504c5025603f8094855b020c156417d810205f2048c07f01211186042846084cb0194132414380c6050a09fc063027d0506031814088bf021422f4463810a118a049c07f01250ac604182b0855f020c157418181020602402c86d10c51fee436883c8027219c009477b90ce1dea3fcc8751c951fde43a88568feb21d43fc47db8fea1f6a3e2c7f50f891ece3fa87b28f2f1fd43cb47f3906e20ba3f7c83710491fb641b881a8fc320dc4034795906e1e523e3c85d10a51f0e42e88488f77217440247b790ba1fda3d8c85d107d1d1643e87448f5b21f442647a990fa21123d2c7f310211e8e41a885a8f4320d43d1479f90b220ca3c7c8590f3d1d0643b87408f1721dc3d046b390ca1aca3a2c85f0d65004e3a280128e831d0400943ef81b201841f7478980ca378a3c1c0f900c64b6a1eec1d507b91e061e0925c88ef022c23b40af810e02ba055c0870155176e36b85da86931b6c1a4434b8db60d2a137c06b04dd11e6045847888fb022c23e465f8e1e197a139c06b04e509c6035827084eb01ac13a43b98e260ee22a7c7110a9d198e38786628aa31c442a845538e22154a2a6c7110a990536034814c8153021c05440a7810e029a056c0870159176636b85d88bc31b5c2f045dd8dae17722efc6d70bbd13ee36c84fa8cc31c3c330465d8e1e197203ec06700f90d1e36d8346869b1b6c1a643458db60d12386c6d50e190efe38983be876f1c4c1db477d8112480a0ccc0890331065e0448196833b02240ce45558e22))))) (q (q (q (ReplayFast.packedGroup 6 0xfac7cf4a9b818e02f40338021002a06840d18e67014d22ce0d488b28e9b1b3427d41738e9a019c7cb817302ca4c22441c3570ce51d3622281732392059483644d38b561762268c0bd15360c0a11fc16b03a1081e3a684c282e708fc268933d02e616540b5903e82e7019c7a3844920ee4d0c38580692052079425180dd00d6414c220805f004a0054103933f260e05cc96b87a509a610e424084c30d261932269c5d709a5081e0338f47089241dc9a184a300d240a403590530882009400a816b207e081c21c93330bae220c826827b1065081e034902900ce3d1c9a181e501ba01ac829856d00be12042ad82071f7a123c839854d1d5a135c3a9884509a72bd4826420780d240a40338f472686079425180dd00be01fc01b81730ffa1e9410384c320ba1a4c269534380d6414c16b82e520ba41e434d84d2a67f032403f80851f7a4ae4839533d82ca08fa8ffc2a723fd4cee063802124ee4cde1e281989cc70364731532d903a1f6c19a423f847e13e4831423f89a2418c0af91130b2a019c7cb823f22251d3e3a784ea9cc703e4996400381b60a0416b87f91cc61d4c0018070a66b11147804e5d85ba397298ac33525bb3bec2e7507585ba4c52131c27b04c53ac617482812605399e7af89118786065a485c3e51f3d215e01280150db21b5c21d44d3817a0c220bcc1790ed9134642b84d309a1240e75885e690af2454268932b1206166c48581650a4a4c3411fc025002a110421d85bf01b201ac0348021089242b48ea917b03ae21148a592dd0076087c57a87550eb21e2c3c7823f040a0ca442b490b82ca444a481c16523a521b64368af489a7019c0b28f9689a34cac220806b00ce009400a90531e8e4c24224907709a6134421c85d71ccd134699580671e8e112483b90630e16134c4888883088a0374984806b20a6017c83a8513085e240c268890aa0eb019c7a3844920ee4c24035905308822114733d3352099134e0338f47089241dc06e930920ea01a4814806b20a64cac22080bd004a00542cd903f03ae1494422843b209a16fc01d821f04f62bd43aa87590f161e3c11e8205056606840538fbd0572415a268c6e30e0a21ac434883b103e3ac428085cb09a2134c01d821f1cce2bd2999d30908824cca99ac27b11354cce01280152663149421b532d834a0972995c59112294bae2d585da8c071b6c975430785c60c1a2ffc6030d8217fa993c037252d211601280151089097603f803701261d8c3af92d719121fe4038825d12993f3e7e790c9034e3f627e7c1a903463f3a7acc49315353cfe237865c9e7b029424e4f2d846e4a42794cf2b1e7e3ca40d28f3c9e573cac79681a71eb13cae0d481a31e55243e220870b00ce009400a852b121e18f4993490f9136236405e890f06120bdc8d5532788764c969868f96a647147c2c652f3878a4bca98fc48108794c4e2d185c6a61f132c935530d888a4722984d309088a41b2984c0671e8d4c163f69244a60701ac0338f83226b44d414691729c7744cc71d5301861e08dc2d18e3b0dde4ab297dc39f04a94be68c491f50bca47da48ad2f9122a1cf447452f98e5e1cc446c52f58dee1c3271ec3cb1c794bce2ae818f03954bbe2b38569086d4bb61e0871ea5d70f2490552e98aba1c7a926cecf2681140e281924d09d54b9e140827b22814b8e1248deb06894b8603592df8b56180296ec06725b73e5c96cc27b229520fe376883f24d5302e38d8c0aa59b1b34368822ea5970c74964c3c30771364e06b81e1034e14e443280b91b2501d603a880ea58f030434852b9891e4ad62028476a56703bc958c59b0435364e07b81a702f91e46937826e82f70e9c15b879102f6000c0068d928f231e4497b87bd0eca20940028090a5530f149054d9385aa364a0a1c1dd01f2050a952c1e301ea2fda951c40d0da54a86072807c837306e470c465b895e196c2068478a53f083c91e529d8f8e20b294dc7ad0fa14a5622b86528b831f443ed874510e61704382529380d609c401480cca4a30c4c0ba9250a433023c90c44d589aa4a2637e86d2a4eb106c2788819103a1ec43ed85cd0d5e0cc292ec41b1da716942e346a98d521aac769523d8ac6167a720c3991c8148d620c86230b8d3eee2d58fba8fc31f844204df98bb6176402e8df89c2716947098652a4570c6c093834aa4470f2c05282cea43b10842168032a43306bc41384ee82ff00640bf5213846a0bc4160520380ae02ba464c08b119145de49186151145450e2d285c9226737b442150eb822a0cc2843c6f30c761c3281ec0872067092416850319d9a231a801d19b20260adc8d74fd786a644ca7e6c08b0d82198a7ddc6350bb13ee611a85ce9f6f0b743fc4f278de61c32792c02904dd3c8e2b08ee49e3f107478ec6b31e371fb42754f158ad21262788c6810d3d3c3681d9031034a3eda760cec10fb13bf62e48efb8f621f5a77cc30f065d3bde81b81a51f653bc615c82b520053bb606280c30116022475f858d0aa13bae7f082b722853b96045808709313b8611a8edf8b4a172276ec6cf0695246639a872b12313b6e2d282a70ca93b5e22c853a9d9b022c04485591d993b5692684ec9da713b41978ecf8fb62072766c4d70aa53b2e2f686d29d93239c39889309817302c16847e78f8e1f9a762c7b10b8d3ade11a8e3a9d673adc759903d034e) (ReplayFast.packedGroup 6 0x7d43bd417383ea05ca716c3c91c592a6e01f8a9a9e7b15a479e4eff83ee3bfa86dc1fb07d536ae2ae8daa8337018c0cd50cf8e221c4c0ce802f0e1e4b140658a8b03e6003a84bc0670af1328e18b8ca2a10b17bc1ff503d878e40f2720c1291c8141ce02592a08a8f07d42a3407580ea2042826c18f0aa13ade0c78eb18a9e3a6e368923a87df1cf41f74d9384720afa651c3c1076d300e3078eb697ef00b400c8254965703a4826484981ce212257ac35d04e528fe1128272933f11dc43a49998d9e18024bbc6d106f9256e0279354929312c40fd858a928b016409c493f883a39e2314c6ed0dc61ba46c1461f8c3e18a2488c6fb0b5617ea487cb2b1946045c4cc48b38c52330c3158a448c5318b43148a7e9137107420d8a3e84d703e40d280d304d5225e0728c02911725244a7841d129522262ab888789ae153a43fc0d7094a1ff2438c6d30812215e2db8032908b44d414090728fe307744bb87828f730364038426b83ae0fc41358bf68ef712b42a4858a8eef0f1c971474f873e1c323a5c74b0e9e251411b894e8e9f08cc11a895a8e9724cc49f823912691d262b1920c89a307644cf441383ee0faa1ffc6c10d721b1c36683e5a4de09c2183c057014d0be62b284fa84cf1aec35a850e8407133427541c9899a21c20dac03f116505ce2a481988237143c29a40b7849e177a02fc1a901a6080a00ac4e70da5004e36186d1070100461f2811b261a0f9408d801108924752008c17300d2046c85680f507ca01ac8bd80390882005401180dd00221d4c3bb8af50392452a008c11b07ca05cc03490ad01ea004c06e89150b36474c0f284a300be0f3c2ce8ee903fe019c2bc80bd002a0a9405b894d069e3a6c1d1871f036a0f141e190e5014e00440d3900e80bf01a4856806b22f6017c1bb91c105c60d5c43f8748839321142eb825509d20ca408e411b82d6004a08cc445089247aa048c1e3060d004e1f2817300d6046487e81c92216004c048811b058a43dc13d80bd002a02a473e80670af2134444b8563096e226a08dce7d00ce15e4268849304b9024673e80670af202f400a80a7015615a4268401380723f64068801302361d8c04882b316e9046e0098fd901a201a484680f500d643f401c844125ae1dec0388af502360a2487b84e9224e211412ec445223d004e7ec8069211a03d401c80c7017a00840d08fcf032e0e8c882937f00d643f411182dd01a201fc220805f004a00545a387b90f7a4b5c009876700e22bd43f8828921ee1204209912704ce447a0e4c173023201ac87e83e5018e00840e482d70ea61ed412e81a105f23f647e78197220a0e8c73042f982e60f9408c825d034201ac87e81c90eb61d2c16b828101b602f400a80a705660be212ec069211a03d403590fd03921d543c587790072046c274806b21fa0a042208025002a1114224911f224e211421d90f70b7e087c11e82b5220904660b983e500d601a406c8857023209740eb9097214a4cac0e487590f1e0ffc105425d87ca05cc06c8039088201ac034844508924cac102879d25ae1dec0388eb10e9e072484b918504ba462a3a7c069236a46ec852825d908a03d4274811a82334c2499583e5089211143a7885704ba05cc06c8039022a110405e805f004a005444380f503ae08143ce83030ef6322471e811b0232066c2748329069e10dc1d091eb0a62243a443c0670af201a401280151c7242e4977871e8e9f215c1f284450892245429285190a62221c444888b09961b8c3a7870490e32054275485782e6031c0d0802107ca111443881990352097403385790882215c80e8de10e3e009400a855b09ee10da455c55b0931215e12e83e510ae02f400a80a9018e00840cc855b00ce15e424793350e3d215e05e80150152031c01081990ab6019c2bc8441092a215c38f48718346068406c80670af202f4035806900be005472c8fcf21aa421487680a903ae124c24790ef09a2021425090df03920b5c455425d87ca05cc0338579088202f40358069002a1c6c38e89150b3e097443881a1034611144888fcf21aa43b405480a7091e0b2487784d121b6433c04284a1210a3ac416e883290e30f940b989150e3a167c2b6887104ba164406c8039022a11040348067088a24440b78d9300e21d643c7820503ae07548424d93879602f46c94911804a005499d89110a924074913933084bb1c7448a859f0ada0f940b981150882031c0128021002a02340d48871078a071c93b8549244e111499881a901b201ac034805f230a42e48f380f503ae1214250825c90e30f9429285190a62221c444888b09961b8c28088210fde20544388705088e4912984c173022a01a4033816e9b270c0c6c98eb09223031c05e8021002a06ec48880a6907f132c41f530385ca0b748d24eb19d624c0c839c27b2289413616383029b270054011833d049d2dd605e8302953706a406980928f371bf41c0478d82361dec3c641b5818e00840da83b1032d0f9603389151f2e05cc22080c9018e02f40128021002a14940b583e50b32155c2b085631f56066421b847701523d7c7d38fa91e6e011c6c943e582e6019c48a85911ed603841f28db50af21c7a1f2c06700d23d540eb80f500d63e0c063805f153608143ce879b19124b4c0cd8b75069e3e7c1f283a307620f747af4a9b80ce06a454d8f369ccf)) (q (ReplayFast.packedGroup 6 0x2004a06811703424f3c401808f0fc206b46be8417198a14b49ba48039a0233cc11c8c4927a21cf423c8ced00620074202813904ae412c20d852d19410fde6f18801022e2ae41fb871d0aae150c91d830d063a200c3978ae1154e209c19787d70f6224fc56ac23713b9209e1c389dc90072bb4555841d1006202619793e90fb1200e1c389e487ef378c4008457281a2ae408b81a107ee1cc4561841d0e624f3c6f1871315924f4442e8479003a102c20281390a9e41c41d8872520d10fde9e78de31572045c0d0871315fe2bb442e841d15964f4423c801d0816101409c854f02e20ec483483f7104d06b608b848b1006202440b879709de06b426481710a9d2ae656a87311571503639b872b250231240478c850fc308e420e87e09b4305c46d087d89003378c400940b816e50269e88478816f00c400e80b6a7a303049e84b318b5219c432948019bc6115ca0485a516621074a05808f0916200c40087fb0f5a5012a05caa10e622a5a598cb310e622c4aa04cb1d0e622d42a03c08f09154a8639a92a0a80b171ca01d3ed0ca5500635d871e9a331cac68c49bb8e5e26ea9ffc9c50e5e26da674cce90e5e33ea9fec7db06654fe69fd872f173e4fe456753fb95aa2e949fcc239061e0cca9fbc4af01994fce672872f19e54f461819378816f103420280b6a483177c2ed863f086d392e02a80a89bc70f0c3898e4b24824f4442e8543077648ec3678323063a0fac05f80cb08f2007420280a905a2378c12a53d1a61a392c706924127a14b8e39a92e2a7a34ec49d593d10dae4fcc08b93f5a7c24df639b937ca7e74fd49ee93f70e62320c20e93f3046e28ea9fbcd7d083a4fcc11b8a94a7eb1cdc3958c49190a10749f893f3927e4fbe42088430fb61fb49f78332a7e308dc51e53ef8d6213ba9f6c66527d7181c34e53e98fda13c29f3c6e318c91f8649f87e109154f96398935517894f8e1c38a3a9ad335a49a1c73526854f864ea93df8e6226529eecc470e6234029edc5db0cb61a729ecc393072a28da9ebc39514514f562d586310bb54f4e1cb89eca7a3155c10b53cf89ca06542a753898c6e4e229e6c41d24894eee37c85faa6b31c4c18e8e5aa48315740c793588923124436b82170ac212349d8863d09a61a74418c4af0d21124672593bb078620c424882d117ee4902418ce4b07861c4c22b885d042e4eac9d8930d27721af41de817126fe365c20888310a5e12743cb808d035a4f34398873713a94f364c6841b13014eee1e183b70d7a1b3c10b8561092212349d882d11bc64eea725c3c30e26022c233855b10ba3ac40c98e4b2761490649480cb03e62a2c92093a69253066449453bb876e0eec19193bb04a94f2e63791fd18c94f2618e83e3076d392e1e1859f042e1af435a83b71c9601a403583eb02d60df2725cf031c9603329e3c73d0e5e23aa10bc713042d4f16317861714f547de33891f6a78715dc29d53c18ff639e29dfc0cb07d54ef60178a8aa777006400e819901962a2a9d0c56907961c4c38f86d70daa029422b93a1276231ac79e869d08ca1044226843b00b6073c0b8937f27734edc398872b18d94ede63787371aa51fa63f483aea76b342c298930ca667290c39e8a26a61b4c84398930ca643316439b8d1a9a134ccc6844b4996be2d243968b4c96bf1cbc39c8b5e9adb4c8439d87370e7a35b2990d3210e6a1ccc63b5321992a1ce463c4e0da6421cc470653b1a7624ece39a87370e5631ea9d8d3ad0e624ebe39e8d70a75b32643978c789ad3324439e8d68a7574eac877c73721dd4eae5b0873116494ea63e38d98a74f007412a53a5884e3cf2064c02501914e8e26f8032a74312bc54584051e794e7e2b483cb273b1c4c90640c981922a2a9cdc4ef27331fb4420539795164e5620684050bb14e4e2138fbaa72307c40848198a71f21ac3e98815065e1ac4276538d8c6616ac9c4532da65a13b2269c63309a547de2bb91f6a7170f8c1bd53898de617ea9c3c7d506694e161c88385142d46b6884859523594e0e33486711ac14e06019832509c31384369537f899a365c92b84ea9a4b15dc692537d8e56265a9bdc39107262a329bcc4af0d414dde36a8e8ca6eb4dd4398873d1ab94dd664293738e5e31c29b8c7310e6e30929b7d0f725de1cc45a6525f9b36497c9484d0ba6da1cc439e8d0aa6db313c3978c5898ab34643988c54a6d72cdc3988b14a6d320144288658a67f4da439d873d267d4da69b4872f0e5a31da9b4cc970e7231ea9b3cc650e5e31729b2d2ef169a1cc458d5361883649129a9d35325cb1cc49725353a6a631d29aec4270bbd4d662a786bb0e22085a9aac3851df14d4e3978c92a6a30e2477c534f88624d3612585dea69710c424e534598261cc45f253438e6e31d299fcd6f0e6231da99ec44f02dd209e08b84f1104e06aa99dd32d09e14cce39e932b98b24c363958c56a6131cac64252ef8e7a1cbc59352e78d421a9431886909e433a1c2ca8f209a1334243958d0aa5c71cac4df52a18e562d32906c6d70e3d44d60f4821aa1ef2c94877c72b164d05ee16c817a97c7034c5f14ef183f22d6a3f8c0d90fe106d606981b49dd73bc47754eab80ca3aaa86fc6cf077d413614292e689ab1b6426a486581ae2192606c03f1819209616f8824902303844084807806e201a57ac55d209908ae1158af48ef7) (q (ReplayFast.packedGroup 6 0xc7491d93c903314fce1c98a32a7d706840d5871327d212449d5936525cf4f4497353e9834206ac23d847d019600bc9e893e5878624a29c3c6b50d7217ea9a8c4af0d394b9e5458c6b0ac2167c42e92e5803a2122494c19912520eea653cd0b261a14b4653873118514a8e9be89d4a4eb132c3a24ec1822e4fbc73c4de38e6e31224f2c23713c9369e2658ec098ff1f0c4c6c5a90ce2179a413c5e10bb610c46d341ab83564ed2359c30f065906b677d8334835706b42ad84671bc606ac359882726fa1eac2cf898d18fe4f826d0c6cf24751ace0d6855b0356119c6f1808b0d66167c4c68c7f0422368493a872b11c6033293ac8e90199368639b8731125a033263fc63d06061a924c6c0ef25cd236618e87d58df60df2359c08b0e2606b42ad93cf03561b5c235845726ca4ec49a9871f022e18f43ea86b30e5e23644c684dd0dea387c38683b307061b4c2d885ab006631cc2188b310bc221441189386931b1cbc9d8863d26ce0fdc26586e9170a13b41878813103a1d143ed898c8d671f549d89365022e147c9d8863d26ce0fdc2658e33172220743f6830f0de21f6c359898d866625662d082310bb51f569d893650a3e1cc439e81171a5a0fdc2658ec127c91c0e7608ef887ef0e7471141ab835a156c6f181ab07ee1f544c6937d18fe1c0c4ac47d5835a156c0d583f70f561cdc398853113a91eae3ca87ab13151e56398873d137d1c0e11c899108ae169438188390f5a194c332869d132a265c31b8b31131d1e4e2d286070c6e17244dc88390f5a2cc2381c5a51cf217242088607093a1a74352808d0cca0ba43298dbb058106ae0d58ca10e06324429893528e074b942988e0c8357378c0d68d5b022e156c22b81ab0e061e4c3ca87d5047249d42cf81ff209213c4276841109921ac424e854f066602346d05275822e115c93a913306660c3c5c8872f170949d608b855b20e11e56398873d24ea08e4951859f03fe1e541c2853117b14a8e39e87310b4a045c9d893e50fae1ec43e38e790ca6106c3329261197549d608b8aab15fe2b949aa852d0fb22b343f6841b09e11e4e2d2811708ae1e4c3ea823920e21bdc8ac87d70f621f1ca0185c8a26716943eb87c70ca619943d88e79083644cc3978b3118e633cc6165159866a0ccc1c186b10e1a181c27693990b9144ce3eb87d90f621fb473c8e3308364d9c28d8c36a0e34ec42cf81ff209213c4276841b099630d428a8c62a093206440e87b10f2e412473c4795822e0cd499d87d908221e5424e808d035d1f5638983a31592217490f872f0a622b023c9c4570e621cf43c982390faa14c4834c2390b4a29e41c883350fae1ec43e38e791806194c20d8d650cca33cc65d47d58e624ec43ea839115291f5693a852f19a51e4e57f8ae50a5a27945668391046e49d2381c703190a1cbc641853118e11c0e39893750a6235f20d5c11708ae1cdc3958c850b4a06ac56582390f261994329870310a11e4e2d281170f261f5c3d893eb0b911e4e9a88335072a285a0d5c5a50e561cdc380855b08ce2b2c11c81ab0e071f543fd83350e0617220d5c31d0b4a022c22b879310a2194c33293b111d2167c35081ff1d4a06ac0b883bea09718dc3865049835e1044046849c9fcb18dc75bc39d0e1935e6311925c9ab74eac298936499e718e434e49c5861e0e1419649a9861e0e1411c832c934716943d887c7280926163328652835b209c0d689a313521cc44c249a3835a378c4d180b708f212bc401930c934706b49b589c5134533a633286a0958f015405749c58e62209c6f18713261a342c55d93d1187231442ab8479011e08e442e8031003a102c05782570a9e3f941d887251fc1268e0d68de313064dac4138cd71a362b64688808f0472344466b8d0b27a211e4018801d080a02bc12b8fe3083214b465349838e024c32390c0ed060506b641381ad0e42257e4e8873113211c866f1940b1bc6209c0d6895f158e31fc22b898313461cc44c685a5047210749e8893f08f220e4018801d080a1eb412b91590e42194a4d1c98313aa27144cb8239083a1cf449f89bf1082145c3f692451361260e4d18731130531fe4ab8731128d2b1e413937c95730e24899893e92bf257c3988958904f15741fbc3c51d6d06b66f183f7035a02dc23c84af100638320d6cde307ee4d5c08b81a108ae32844138ac7011e2ae4398935318fe155c20e81ac957335e420e81ad0aae4d4a413cde319d22ae46778cfb0aae209a675c40b254532863808e0c87ef378ca0583f6900718f434e48018c624f542ff891125150fde40081171bc6115ca0683f710061cbc650871d0aae150c1dd923b079e0c3436286cf063a33ac04787e11ab62ef43758cf3065e1f5c3e887c70fba2cc41ac8d5504b618dc3004cf3870e29ba675c72f19d64fcc5cf93f90b4a08e437587d70fa21d143d884cb1cf2336420d851b193532866f1880110061cc41fb8457281a045c0d08ca1011e1f840d6841726ea320c2968c2e99431cc4620882784724f3c6f1871327ba4f4442e847900620074205813904ae153c82783b10e4a4122401c3f708ae378c400940d022e200c38e85570a8648ec186831d104e023c3f08d5d1792328419787d90f2a165c0d74ca1870e2a02413cd0119e64fec11c87d70fb21ec43f68e791c66106c66e851b1941200e1fb84571bc6) (ReplayFast.packedGroup 6 0x2d3628f8e9a941b50e45064ae588b241a2429cd4115ca16945e28d2d10a62d324e2cbb507aa3502429c239061e133c3788853138935be9c1940f1add50e618786f1100927964f28aa0a86f15a442e4fe58de63f92a1ac6f70736412a8fec57123f94e7e2d2865495df19c45774e9b831e0f1474d855d031e0f146d7855322aa4e7aa19c2bf28631f14421542f938a3bec76f542d84c217a2a15c4ad0b0d50a62578ceb1515508e94e8652a7c700c4273528189de4e647694da184721aca598c459083a4dfc0b8923a933b4e642e74859883a2672416d3b1284641c494083c50e264d4c685885d0aba03f4266942708b214cc42c8171240a20b43e3937f267e10449f18c5516612166931933f0c7a0f146d08858a84f30fc3988ceca84b0e145185423a0e24ec439e872f189212dc2998c36a843176402e824ea83f1bb4a0ec4cb1e39506e094834aa83303042c6541789be4842a0ac4ad08f5504e26f86d2a7d749549f549b1861e08cc4d85411a43a17628fbc6c50e19277e0b589de90b347dc42c85daa81f199c6b249dda81e2b0417b89dca81f0bd41798a30a81b0894300540587d60eeaa01c4ad08f14ffe20b924490b3017442c47bb8f7620623cdc14b0f354fe622c937ea7d7133490253e9803600c421b4e4d8dae16ac72653e399da105c65d430b86160cb24f3c9e7071a0e3c4f449e793ce0e5c580534b8ad202849a553dfa7964b96972838527c54f2e1c98395071228129e1c393072a28aa9d0c393072229da9cfc4ad0b194e7697383b6a7131b7c37286e1179d4dee593839714014dae04483baa5cf0c8c1928032a5cb28541c88b8ea5531cec5c2529f874205ba940c567078a4e72930c30d065948263198f26a3fb15cc62d51f79b4217628aac1fb077541c636b89a2a0d3133c9e150498fa620827d9c40508f93c6e02980a69d834dec6484cdf819214ac66f4b318e622cc46394ad584722b526abca3b0e7a29da69ec6fb0b6e1b4a695c05301d2029a693c5770ae234aa688c39713e133ee18e93f9020648ea677d2552795337e12b80c899af1b3c1db4ccd87260e5451e4ca78a52334a64ed2090e0931562d586310bb11f861cb80108f2731240478aca8b271be436941ad835a39e212bc525276106ae2ac84d700ba016427d40c98192315412b8c9d019206ac38987e11a15095e12b8c9d0daa164c10b4257993a06ac23d84af100606ac23d8c9d08fa10342579389080a0074017803101921e4c12b851f26d6329c66687311a22335c56c841904724552666cc4d18b2314c8fb8c4a8f27032c36a83c3042e1e4c6854cbf8daa1c4c18e86f70da532c63628600993b032498649bb863a0efa4cec99d1da526d6265841b24ba267678d884092bf1c742b18855833248ea428c41d1d81205e2658d1e8fe708e411b89d68f2b10749bf4491837a0b420d7c26f0c0903260d5879509221c4c3f0879509221b5406481af042e158c4af4795892206ac3ca90711f6641a423d47958356032424886d5035e1fcc3ca89bb13461e5a3cac6d513a2268c23d84af0d3a190c3ca47f38356032424886d5042e164c23d847d095e101434e86430f2a1fcc40b885123d215dc2b8851f1a4d214620e841b1939205e6ab8cef096e32fa3f9cd3d19be12dc65847959ad633ec25b8ccc89233834064c1ab0e26032436a84910f2a158410b87e08f2b06ac24880c90daa1c4c23d847d019600bc3f083c3042e1e4e2b189288923032436a81af0356115c82489a309221e5483893ff0b4a1e4c332865310a2215440b87f3133a1cbc4c549b1870e0cb24cec9bf136a26748fe851b13611e4e9ff85a50d3a4984303874b0b9221043f6899d0e5e1e4a4cec9b5133a4566266841b09d5412606486d5035611ec23e80cb095e00c400e880304aa4f441e182170ad60b440de9048a0e302dc5459069895e200a4d1c7132551164e2b48490819306ac0648593035641a49d840c9835e06ac4d193b120e215842cf93d1019141c69d8847d0062007420282572756456494087310e264f7c56493dd20e2320a940c7131a0235f457f907113a9456639b872b0e264fd45658c49190a41c61e28563083a08e474b871e934706bc0d58457277213349fa93a120e24f744d191339afa1cc464150718e561cdc64289a3189141a636b83c3042e158c2b09402819303240458a8b18d60074073929f014d413e02e843aa09324241dd4fb3a73e12426ecc41d1bb1268e20e89a3103213aa0d7d405035e06ac3898e0d26a61f869e892e708f506bea0281ab035e164e05b93d1151506be9f49405035e4fac08b81ab0e26115c2c987310e5e1f842b08fb3022e320c564823920e11f869ba93b11582169411c91330666456418786f71709164e9f49405035e4fac0d587130342115c3f093d1151600c4017801d04ae04e497385929f674b942cf4593822e4dd47d98239209e164c8348c7a9f672b2c39e8ae48fc3045c9dc93b11afa2bfc26685610472167c0ff904909d91e5e9e8847a835f4fac0d58701280a1f8408b93b9276213342b0859f03fe13b440e8797035e02349e88c6a8fc31cdc39581170342115c23d847d018200c4017801d016e02b412b81392502312404787e11f6608cc5405405834206ac1e18491280711ec23e80cb005e24a2972c56127a2217454592e518d54fee07380a6a7f3)))) (q (q (ReplayFast.packedGroup 6 0x51e41d0827528ee153c2929170a8ef159ca3b517187d241cc2c6850b22e151e652e80bf018202f402b808709ab49cc26a852509ae159c2c6854f28ef06ec38f5475a8e21a82a39c319063600caa37c3c9084a51ba939c31f24e5031e03580c6a8e323e438f4cef99de1a829f5d2c70d4133be21f8cef00ae1b5c96380ab0ad24ec447c871f1092167c947c4b10d2145c655f88a5251d33be2e8866295e723ec9f54adb8e622b2256ccaff15b22b6c5798705099633bc93548a5914a45c204dc09b0cbd49ce19080329ba30f541eb8a1891f349cc007400380ca000a21fc0a507961b5c47c8dd11c0210142b3843f08f934461c98d10a8df04d463c546d84c245e2a30cbef07ae2e3a0b0c16106f148ae2b98d1e9ba30f2c36b922b0ace04ac6e8871ea6f706342a94dd1801e4afc6e881caa4570f2c02b80a520e61b5c21b803104e205e4a2f4c79a4560d2c18c8032969731e45a548f987961b5ca3048a5851a09dc7bf47e1925a23e445287e111d133369bd8ccd152a0e4464c546b9f3646bc140917ca8d3133c2bb926aa8cf28f4646861b186d51963978a30a8c707440e7820d24ed5186387945f8e3e51762b193b0966b2cd462b545799a6105c68d5451986e312420b8c58a4db1bf4936544f814a3c52a24c129069951163688378a84f371429a4b6b87a60f545b55171a2e241347c64b7f97be0f5c5bf4b3594be0e4459a540587aa0f4c5bb53eb83f20dda668ccd1096e33fa747ce8f05360a5c1438f7ca797041408386d2a7931c3c38f53a183de1632585cb0b22e20a247c6537ba6f62d829c2c6f71d6d4bf62ae854ca4c728049c28a3ca4170c441878b6e81370f2c2d686d70e1e198c257809b0bb2101490592e908ed482e1e5870f2415026e1e5926305961a6c04d5263a4c6175c97e84d327614bf693185ad0cc612bc34792e58c7a4ec263cd3a118f20e545184b4b969627d41cb8b1a9ac729dc1308d62818f01a406383e906ed4b76272854e9d632a441c88c949ceb1b846994c238e56308a04dc3cb05a20b2c04d830896170a0c14c8f7e837b279c5854025879600940c7855d1d620eec08dc1fb1211009683885ad0cbe198c257808b07961b5c23b8025080a102c2ec8e7524c64b7431e8dc90d36085c1678567013606f41de83bb0d8a23ec209811aa5bb4cfc931c6d7246b0f2c387915496174b945858b25071627fa8aac5630e3d39d601283cb0e1e0c749e48e5b0d1e39d434d809b059d279e9e589e688cb489c6358465245d3c7e96e832c9b5f169491a4dab8dce34c261ecb8f16631cc45ec4b01847208dc4f14abf9eea424c8989141228e220c87a4a498c46189430e8a4891eb116466d45c18b8214944164011802223d255cc86b0e09298e27589a98996298a2e0c9a90e023834598831d062e1af418689a90b4a511439b89a31b5e2c0455c84cd0b822a945be823924c52ae655f8b83187a08e455c4b0196322c0458984cd0dca3c7a598c9a90e0238344d4873713522cc43958aca966350144d494451b56509c41687010ac60f1439593b927562cc411c90690822106c24a8c3719be51448aa92fc9b571cdc36d89a3078a36ac598c7010e564ee45988c489b5720b46d5872b18ca312426593eb10b151164c189a88b8316942e054059d0a26a29a9c6251471316e26684cb18b526a69a9944913513a2620e944493531af44d1831d062e36bc74493ab13524ee4a2c823920d22bde20e93dc93532bdc67c8d4b17a2324420e89a89b5f0c74368882d078a063c6d7858128092b363988acc935326a4a26cecf04054d4e9a9944d1c1a4d4ca2b944d28ba20b46d583c5289e4ee45988731188d51769a9944d261936ae2be8daaa8b71da42615457a6a65134706945728b32b243988afea8af509c98687130c064ee49d5823928a241a420d945599a6514e3988c34a0d341a410154518a2a20b2a26c51710594d4e9a994492899513e6a98b311a0151361e2930d284e4ee47068b3127b94e0e11a8a94a6a751249a95155878a061c8aa53539c1a0f14738882d0ac61c4c9c18e8d0c06509ca27809d2772340c9d5873111c62b2463182390aee48ec0b88187036614f42cf882b245a1fec9a946eb8dd21bac5d853838e262bfc69c8d1b0996180c5b08239289a334c20d9382a89f489c66f84ad18d55136297882ca89703042c75449905a0f142b1871310b9511e39d8d50a88b106c64f54438836189c7dc5441a60a1f62681c4cd099e340a94ed29d24092d365a6832ca87f12941708742a87b1be436988578b6a215a2e0c6e50b8150ee69e8032a873017421c94378062094aa13c3c5031e48eaa07cc6d072229aa9f5c625147949d693a8838905b20b49d853538c0e3b7a931c41d127e4e64101504ba7d620e22e0c30f07121d1478e85c110d20cb42e2870499df207c4344bb58de6412a4f2c23913c9214e9cc893e905b20b49ba851f0daa0f143898a9d10a52d3677d8e78941b08e411a89f490a7498c5da8cef078a2d349a98d0b284e03f4266845910a60c7459848538b4a4d9407e88530e6231745c285771419214e4298c7a9937107420d8c9aa70713ac834d3991cf133be36a83c50e262a7439e872f176a342c5a6926318de31245939353159612dc20e84590b4a08e461b85cd0a3633bc41c47518ea220e274dc45922ad2ed61e28713286d) (q (ReplayFast.packedGroup 6 0xf24a2e809b1a6a363c5aa949710ea525610a81c70a92167a75fd2c3001e1c7a393c727228d138637c84e0847f14d411f94951d7e51caa4ac23f06360f24a4a4ff5964a08cc51d42bba32244ec15d8ff4a92f16b443a8e9b8bbe016c74d4ff79dd6464c7fb82bb227908fe1e48129047e38b2870c08b21c1084e1e4812904260742a4ac12928c5524e2c5877b077307ec1dc4e9b9d364902551c3d507a62a8aa48c0bb060552061e486d70e3e1c44727847b08461272a3fc3d11619185e3178617151151d65938a3d159608cca3f52dd831a4b72944c4dd25112be638f8af90399515e05b8478a89716b4a10c6810cbd505e34d865ea80b0a9c1d5527b80ba1762788c6311e21363e02e927b086d0fee9638302827b04f41fd4865808621925aac8751b1e2d5295bc6cf044e508284bc317068d363e34193791b6d34d62d688750cbe1a6c6fc4d1f83e649da4ecc02d1b1d23d668f88f51a690d9684b81cd03a202241b2810313b2016c00790e1880a00ca824c47d0b5e3a6e20285de9b57006c018924097a716b432f86630d062d5605b8476967b515c6804b37894e2ac2579ca010e5627fa56cc0e927d51baea26929086cb00c4016871124ee4adc06581c19c9e003a063c40b08ed026e9d88525013502f636b94750dae2974a0b409ba90241cc36b93b101360f242bc915481374ec42b180bd18aa1b5c0e08383199a06f404d85df0d9a1b1c36785b10b5a45540dd81eb0e560d04666856d0a9e1baa04dc6d7017a31549d881c1042a06f41c180c70ac6026c0438055049e00c42d882250bb20d942cf8519107e02ac24a922f095a197c579858e907f02fca25436580aa093c1128ccd0ac641cc38891550376070c426859f0ada15f41a0865f24921a6c3958b350e62311c61a841720da447c87691b5230a0d947d34341999a1cac59a8b590e622c945f7883f19150c2e543839116a907069d88563013602f462a86d70616177c2f085a10d8e16bc2d885ad22aa06ec0e181c106822b6459b872b0e62311c6368c35164a2fbc6458c57082e0c4437384cd1e392cde6a4922f0b3d2b662cf922f092a2b6457f8a9516c2346c6698d01087e08cc20b913e95b338349dc93ab0e6e2b2c51e8c4928a208cc74d430b81360154127803106151f863148daa8dd74ee4398857718c50d0630386cf0d9a158c2c880870342153c2a9856d0afe15f423c80a10dd61f84019811302b6051c139834115fe2a545b0843f046644ea1a0c3e720e602349c4834115b21c1459b8869103e525c59e8b27046628f259ecbd323311bae30386cf0d9a41cc043808d0e560044019811302b6051c1f382730dd60d0459b9405164a28ec1198ac8966f43847ca9179221e03640ea886c93bf0de40ad838086174ec42b1809b017a315483986d700aa093c01685b1044e1764303830b13be1c5c426859f1de20154426859f0ada1c5c127802d0462139c91886dd20922cdc3828d531b062d8468d8c25167a34e2824c72b0e6231b45928bef1916315c6318b3d899a4a44824926a93bf158c8aa89df0ec10c2e02a8607049e00b4118856320e6023438891550376070c426859f0ada16042be8b3d02de0534a4886c30dba0dcc2a9834108de197c34d830b15b22cdc3828a951a0232641789457235152463888225044e015491883790a8a524259ec56d0e22181c02a824f044a089c118808d0742056ca4992310aa61b741b1834108de197c34d830b15b22cdc3828a951a023264178945723690c2e3958731188e30d45928bef18ae2b2420b8311061647741d390ec8683525456c8b370e0a2d84612843f06812cde43588690fa6207ca4b9291167a2cdc9878b56a92f30645ff930f18095256398872b164a32445f78c8b18ae20fe63183110b5220faa49c6c30a8a0e04a48c495250602aa0f5c27124d906160c281cb03d6044a21fc43f15fd523e61283d117b151d618a9288a8bf11ac24a52fd872e0e3450b409b817a315436b83cb014a026c9d8856322aa1c3c36387110bbe11f41629474902f1574272818d102e500c2a948178aba4bf42a78479031a48ca3b7cd03102e341204dc0a5079602f462a90730dae16bc2ef8249058a026ca2f93b10ac645543888747291e1d84666948d28e21db43b786510e562d62a47c563005e277e1d086bf13be056c95b9287070106260c4854ea8bf0f2c36b86cb28bd52369bc847aa9171a046db40bd817a520636b8713078a517a05ec0bd27aa18c4a4082c50d4952263628315290f1e4430054858df6520e93986d2a8c35014a305481a6b61a925b2c3d316c951fe593929117e141365138cc9872627aa424ccc90c32293205ec0bd05664d6c4244bd387a20a9c5e94849a76221242928e00909302f415993b10d42158c02b86d728e221242cf84b110ea1a42512ca17144a0f4451e4dd184064c32501cdd114062812452c8a51eea4134898547d96763b06533839118c52d667608b58a8f7344458b9479872a28b29e1d3c3162a0e5c4f7547784664a42a37c37d021a1b4a21fcd89054e309205ec43f26b602f28b8c4491f2d3bc62838509246133be778816e94bb1bf427040bd817a1a9226ac5db0d9e0d12092c125006502f621f8057010e1b5c2e885d719de3804202848f14ba02f405f80c128de393c95c917109aa06f28b8c4d714ba02fc07380c10ace) (ReplayFast.packedGroup 6 0xd4484854ada95a45ec1ab91c0a95b0d541a9917ea957013c2ec825496370e2c1c38b1aa95325ac49e82611371529e2d586330bb55296634868ea10b421494385de8bbb1ffc2a9854f0bba528e2029402a94311bc69b549f822e3be2a4ec4a10981526e136824ea93351cc0198121068d525e1e0834aa4c70e6c97a46dd8b6a18020f5c399062a1b740f547ff8d9a153c2a9840d28051fd6388855d10b91ef62568476857b1b6c15e45fd8b6617f23afd3790d061972231c05d21c107ae1cc81ea86ff01a41dd810900650abe2f291d48013498c004838707222e42004cb2707162c32003c96106fe2092002c65105b612a42428009056e001c0028461055a1ef43ff4009890a0adc32882db01c612a400480950ebe1ed43fa82af02ea118a005c061001552569378272a91f00e407b81a301b205f45aa8072a9174a9407a877f0ef20472a44c0f703aa05f2608ca9b1822066aa41c5ad0cbd221e2ac88869b4f369c77c4f6d9eda066c7ab442b88563eeaa40c42b1b9151de1888744a8eb0c4c1e88358a8e30f0c1db54678e9a177aa28ccd70cbd513696b8072a8930954129941d878e0c541cc8346966f15b459b541387925122a05c3c3059530360698c0c826b155c09a52dd8aba4b7284bc3c1212d398e0318e62a56707b4959486d81b221b29ebc445007a01ca932c04f24c94eee375882ca63b20643d88fb8a5c320ec2e7529b878e1c7a915c05b086d4516348869c9feb032c3464ebf810e022c24d4e758112022c2a94a5da4e629726c7c3630da534fe0a3837c9a6b1a149dd4d278d861b140894cc9878a0224061890926d502ae07280aa980f16bc21285d882f703540bd4bd38bc2176c2d7843696eb4afc0074b6d8d9e1b041bd4b55a5a61d52589c5f90da50d962d68df910e906ae95e816e81371bec300401181360d9400885670355222637d84d92905004644483650ace00441e5809b0dae2c4c9d84b3f88fa003a59ec5b10486176a597c3cb0ad2483258ccd27245634fa517d48f193121ee0f681c686cb28bc2b4809b093a004404d8a2f10f6240c2b483cb0dae14d410a836522a921ee2b4887a945f00441e5809b0dae51744448a2f162708548aa8c07039a2be43878711023e347c065847b001d28be29a89038a324ec2444d45d10f7004436b821690e716c46d547298dfa504a11fc11f037d07263148e748023095c04d801107060724439872928ba21eca25882d18aa108c9ea805d0c6238b436292e1047d21ee0088383039221cc39485ab0c621b5c6df8df929163904416838307ce003ca448e2c90e74f5462a805d0b5618c40de824f0fc31bec1368600839300441c181c927621ca61e486d722aa1b2c716434186820e5c664434196220e5451341c980223334a2e809b0dae4ec437587292442489c208872b042a167c28c856d0e622cd46458c630682132c237926b0e4607244104729a7620044666945d0e511e5e3958ccc8e531cac59a82150a321cc43944757965e0e4452b47299916526463184cb248a204c40f928524d51c969eb8b128e47503c59f46dd844a49b2301cb19072a28ba15ec3151cb5083e15382bc826b15f470f4011a8ba026c9d88011289631549ea8631082208c409a8f23085e489c35293d116ea083c63594810b3e15240e3811527564cec9864135802218c436b93b10dd6512c09a83c922aa1c443cb800f05534b0c352413580224f5462a93b10a4a363a008c6d727621bac04d8011026a4884913842327a2393c3018729055104d600886d72762517409a83c922aa1c443cb8722826b1b5c9d886eb002204d4154c6dd19322bfc54a8b61184a10fc1788233055251da36ec73728ce1b7209ad3b101361c943ab83c9026a08546034757a762004436b86eb0e531cac56d8e0d27561cc46458bef147616a433882a728ee4a6c32a4725a9361c949d880110dae1c448aa83c928162db4375872b0fc238349d5930d0e62322c5f78c630b520c44a0e413d8eae04f43374725a9364ec400887970dae1baca2e872b292e0f24391c6d70dd651c475f86a08dd71c4c1e291548023095c00893b10dae1c3c8aa83c9078a026c3919221244e104423787251a362bfc54a8b61184a354c11986ea8e4b1cdc62c9475289a31ba391c01127621b5c387915507920f1469a872328a21cdc59e47238b5a1c946c785d90c0e1c8c64c8aff152a0bc48da47258bb6181c3918c9915fe2a545b082f104664512391c7370dbb3234a3a86e10fb621cc3824011a8ba026c5aa8011035710bc24e401196aa4ec45e986d70e1e45541e483c50e5600440d58731186a322c30d8a3a8357135c38786d70356093c91886dd0b5a197c332822704624eac3988c8b17de1ca4948872507ae1f5c3e88b8f0f86207c43d401180223b342d6870f0dae177c2ed84250866181c56d93ab0e62322c5f78ff50dce4a443eb87d10f86207c39487230e4a0f5c5c7927310f74a244818c628e534a443e8887b263a05c4444865f0ada19943944bd38dae1c3c8aa83c917a52d562d693b101362d542ef922127621b5c387915510ea08c41e4945d01362f4ca4a949b8e561cc4a4ccc57186a105c623549587924eac986933b022a52525aad3b10dae1c3c8aa83c9078a026c2088b55244e11bc3959497a7561cc45648c5717de3fd43758c6c96ab4ec436b870f22aa))) (q (ReplayFast.packedGroup 6 0x43040d39036803f007c37b889e803f007c4498731114d06c606280c31d9a148c2888586803f007c06180c501763c9400b802907d60a643d388950606093c0d842998186007c062808b005202243038299117212ec47f84db0a3512ee45c80c3018a022c04485e30c1e186c30a84bb0a37154c2ab9322897722e406280c30d9a137447b858d0d2214b4477880311e50a6614c8289003e030c06280bb1e4a022c01480890c0e12ec2aa86cd09b623dc8b980bb018a242a25dc01f0186031405d8f25051212ec1f5808b0112146c869916d22d214e446388d507a222da28dc01f0186031405d8f250512022486a80c307d60a2400f80c501763c943b9917e8977030c1f5808922de46043b990d683630a2414c8293225d0016303891f0d4a246c48f851b03622414298860712021bdc06295030d1600a406180bb010e009c00b80051dca52f42b485650e1a086c1cd824f02722212002c02904e20014490890d097623f2002c0051f5d24ae18e8e70800b24ac0458fb5010e02242f2800521a924ae8d285e522d5248e044831d0779247e491891e924b069c7e94923923606c4a8180c50c0e451248fc0bb0611246e28d86fb0c0e3adc764451b8362181c28d80c50186007c05d8f2525be1bcc7644885810e022479b8f8b1eee3d1c15c8f2b1109146e0d8851b2a06031405d8607121745141844905a2ee24aa46fcfcf1af5146e28d88bb81860faa28dc1b10c0e241445d88df1216146c468490b9962242a46fc91b124522ee0d889050c0e22ec6ed891b11bd22ee0d889052a0603143038ddb0d22246c34f88ba923706c4a8180c50d2200a448d48bb818a1a4449089251176247c33483d51f49146e0448f8b0a363d7a6edc5ab0de61804658d28b25d526660438ff692271b144cc490b81120efc86f8cb0920f155c2a941b18362241676489018176005c299807c91ff249439888de91ef022c33148f189f210ea45cc0c50186162c28b858e913f181c75b48958112223e1e183ba8f4f02241e08dda8a370e9c7cf41b18a361e9c30388c9124e022c7d4891d03623c8c48088ff120a23dc20c8fa68f4f181c379870d073a178c014826f1f06005c4788f8b04fa223c3d39074911f3e2c11180891ebe021c79b80c30572397441283a31215146e44f89071f9a22e4307860d0186009c0148271112a3e0c28d839d029a223c7aa83571ccd22e67e68017005222741388f8304fa09847bb88b907360952483c91d0c1e228a482c02b002e23fc21e84591d9a241a480c02b002e3c8ca648454836324c448e8579018a030c045802b002e022448989050362162c2ad8ecd11fe10f4480841d1f4d24160448f5f01163eaca5d8573120e241426e85549f9b181c38680c500523f3437b8691123709cc7d785e51f05227e44f892291e34bec7bb489f913e246c313853311e1543e38e84270c7e12742f0923f0d495436018802f064d1d362b2842f0e9a36e2a57c02f09c634dca57854caa170f0c91d81f3019954261e1939caa0f119c2bf854caa0b16b401783250cbe21d41de84af032a11daa81c08b10e94d36219934caa030f0ca0594ff85a253f607480a8a9f70e0c36a86db037a052c28e907302dd53e620e8ed2a9ef1a6c32645c58b8a27daa18c2c128621732a7ac385172d51e620e89ec9d831cac6324b3b8daa2d0c59d8d119d820e4ca3c4b3b8daa1b6c59d8d11162d2d0e36a890295c31cac5304a9993ea2d0c11a8a9890c70174431843a95ab2b54570823314dd53ce11b8940a9e31cac5e254ef8db61b5c128871b20e61dc416752ad8b464ab42e354ed83b606d2a75c48f087953a606e93d6a9cf1b5436c86db194a2cb408b899aa9cb1b549d854e397861cf45c754e18e6234e2a67d4cf0d3927ae4f581171275537e38c86bb018a39d42c3542d8dde50b2a6ec39b1c4542c68be90b106ae4712a6dc6d907962a72a6cc237070e0c3c8a146058c0a1e441b486d2a9af102c2a28a8aa9ab4f2c01954d380a602baa68c3190689297652e8032a99f12c474e43b983ea0ee2a66c26106260d62a65cac5190e0a9c5f44005a31a45cc0028feca99310f42908438a98f01840318f54a98b12948b154c380c2036c16a874280830fcc16c8040a98300c4014802300360f149ce479d8db21c442ac871e840b1e7410254bf8aae158c0cc54bd8e3a0b3a055c04b015551160e08405001d1d4626685a5083a171c22c8750a49f4914265924ea8430f5c18983aa9daf133c76b50c58b665082308d4450c22069c86254758ace13ea604c681181151160d486109f8f06a40d18fc6a4df1b0ca225039991a2fa41eb8b88a05f08941b7826e9f971bbc13094749f6b461c2f291f29af735ec7de4d739ae63ed26bdd03f034a40d26b9d02f034a40e2308cfd503463f2a304c6111af629fc5488609150d2a1653f89ff0472278a53dc233046a2d3a308cd73150a29f43088a7a950b182c30e8a849ae71864312862b1ae535ee9378d7b0c2a35d2937c60f0c423602440c6271af5082e440820a9e4b3c940664071807601c23e6c03b00e51e3e3c787cc86cf09d4138836724dd04fe07c813ea9773eac29c8fa8a97312b495a54b78be609c2a5ac5370331420e0ec908280e30a3403854b3a19e1622a58c03700e50eb618983aca95f07d40cb4fc9810602047e452bb83ae4aec4a65091a126) (q (ReplayFast.packedGroup 6 0x372a011c027004600f474c84158882242c78040b5a63e3aea011c02700421b6436d82b3007a10540118e7b1bbe201c0d081a9128a383a011c9150e321b5c36c82b300ba10f4240849900463aec6e540238dae1b6c02e8255044a087401186d9122a10f4240802105661a4c3fb89451d76375c6e98dc105ba00e403987530eba1ed43d282ad102213042cb864f1bd202d46e3922f0a6e523a3fbc2b30342201c6f045978d2620442608de9093e07d408044158db21b6c7328e971b9e201c0d081a91bf6061602d8138828b1014a754027804e00f61628e98804f0acc0a2803d0822008438c871b0db21b6c349849d004e373c222891500e61d743d288111bd2061425881af1bca11dc29b85491b8e07340ea948f128a37020d7c4832939061635c8def0cbe1294a0184c109063792013c2b3088a00f40134145807a399498c84451b96009e0138ae882031b5c38d86db1e0601d6043802905a1009ea268762804300840b280270042040436d86d51dd206f41a7810312921b5c5fb802f00321b6474c803b051e01d4220843b088a395c3e48e3680eb1b5403a80f38a5e4ec203ac6db051e413444c402781ba2522010c0210d7a1aec0a281130db61b544a4806d03d205bc1d081f50e321b642cf9427005a008435e86bb028a044c0f986b50db61b544a4806d03d205bc1d0838104e207d438d8719030a0c0434984410c7201d2010c9490db61b5c5fb802d0daa00840a3815702b604240de826f1ce639447498e071d5e068c0ea859710d9008636d86d717ee3a6435d80f30dae252401080271e06037424f802f003200b435a86d50db20c04349803b082a10ec0d7890d124201cc3ae850f0f4a37f429a41af8d3638e40d787530cff4f5c78041af8daa1b5c324849f054a1fdc78b85e30d721ad434981af069e2534059867f0e564cd444cc6d70daa1b6c6618a4b046e2cb220ac9490076127c03680f3005e006401686d70db20acc349844100e61d543ae87a50982120421e84550c7209c475a878b0076018436c827b043e08f4780841d082a22643a0494980320c046da807d08a60c046da8021004e1ae435a869d12921a140668601005a09bc0a286b50d7a1aec0b6816306f607cc08949618daa1b6c1d0891e929300b41388db50d6a1af436a86db02da05641be891f837a3ba2263c6d50db60e840de8da880eb1b6c36b8bf700ea00ec48f407581ba1b6c36b8bf700320acc03a80730eaa1d7498d87a512923a0c6068de9015212042cb84c69293128c01780190dae1b6440884c1090202a421e8dcb091239ea03ac0dd1c3637ec6fb8e17052601d2490c021004e1af435d922d03f207d4089491f807237ea48dc9eb14812456018801d1815243648684431e252436220890d20e63c4c2248db4921b110438d8301121a242c168490d88821c6438d86db1e12377c2248db129de01f40b681691d2e01347738e7b05220744707832b035224d2485c7190dae1b6421a805d0932101421d45fd8de61a042fe4905920a453c8be827b1f352416482828904fa3dd2482d13105263dfa480d0c504e923fe47f913905363dc247fc28f05223e1a47ec3bd03e60eda479ce8f161651aa46ad2b704a1231e5448731146922de87982891ec1229e149827d1ec5227e1e983d516dd14463989464896b1cbc4a143e1845609a639e872f1479043e0878196845728c43988a78840b0f545b241b197562ffc1e88c58833f30145d983d118c902064f487f31465011629880450093012461b873d19750126398872f1859011634e86810d061a943b9804500923eb408c819f1d3a14c4295851f045616348c581f903f607d485d808121e1067e00b802b2a0606c421d408181ba074c8f0912701f202041718357033e09a47149021191212d40d28204833f4784327931922c2468c13d89e08093011434e86830d4a1dc46cf80ed0092088c8f54049a2c201240ac85310a3e05b40b190bb0b1a1c348ea907703f61b1437b832b23c20d24a45835308362c1a022c69d0d061a943b980051d3a011407680cd11f607e40fa826b20e6067a135c0ed0447014403e419f833e05b422191c923ba407485c826b223d067e22190ec828714c428f8584808b1dcc34e86830d4a001474e868108923dac2218fa7008a14c4070858b0b0a25240fc81f509fa14447cf8f551ebe08ac07c8f8307c20d5c25081431f521dfc95c92d31f163cdc0d28960808b1a9434e86830d021dcc74e8f6b0a6e088c0cf8f83250e08ac7bb84e90a2213e42c68f4703a607e40fa80451eaa3d7c07c81a30f1a05f2111c69d0d4a1dcc2918581245a03a4111846f0cb622e2111d227114d067e352869d0d061a043b98e9d1ed6227c0cf854903ea48b42c680e90a221264453419f8c9e3d7c45b846f0cb63e2c11188b90a2213e42c68f4703f603dc0d1819f1f3d22e66fc8434916f154c3668662913f038427b8599113e08ac7d48f8309420f842ad88a790ea10d21f0c58b0b0a25240fc81f509fa3e7c7aa83e11ebd227e2468541297108ae38792871b3e08ac1398885803600c421d422b8daa1bdc38682710456006c43c47738a622452002ceb900091a2e1cc8dbc8a0315cc2804587818a1a42217c565085e3afa014c0170052095229dc459284614ea28dc2df1c51007e3038118800b001400f8ec889773bdc81642999fa2) (ReplayFast.packedGroup 6 0x23fc14282791ef505de11b890f0669034e02180d3034a05dc0be4921805a006412948b787860b42206c40d08f9229e2b2885c852718f46f8805d12cd09f6490827d116e165489b82891ef109f6453829304fa16547c24921924243e42ca91649243248413d90ff0b2a463a490cf6f0b2a3ec248fc149063a4e2a3d7ce2f0f5d171e20e85c692371a046794915862a0e640968348921f3bec2e5490d862a0e6493643a7a38a466c1d390e8921708dc8a149098e024ee247ec775250522661e38dcc90fb1014545487ba66e0eda035c08b00d64fda436cd1d0ae634ea419c1f52855209636186d106f51a6603586988fef045c92684f08f9b1c442ad87c98db64a6a2eecd9f0bb91e8615394208f1707ec2c645bb8b761e2623786628f0b0f1438986d915391e0e36786c106f11de62478fb28eb707cc43d47598d121a3c25786628eab1c2c1d04741862e525a34cc22507dd0bee16a82fa847b08f43d0875a85f70ad417d467f8be64a1a335c5ad0bbd17160ed8eac8b872a2c23c855b0a9d165e2cc871e8a3717dc58944c183b61302038c0db00e1002e06e84a3001513fe0fb814c89a30f1c93444c780d60db43698409021a136427344c1894619aa238c06701da033216cc1d905b21fe220ac08305be4c1a1f7c4091cbd0e96060868e86bf12b4a6b432b8be23b2a156c6111e190a4653083d3143508ee81c8c1907a22f3a0f6cbc9190a0f4460a41b7836e2e1c1eb8be6836f0f541e98b70836740e41ea83d316e506be0d78aa5155a0f5c56541af95462aac1e88ab4831351845174141970a0f5c5f2411d878623f208dcc57132a045c59241018352201a07dc55d0311017e267853a807b12242418fbe804700c41168dab08790036011800d1b69008e01181691cf9008e0068db502c605b436a86db123e008c07d816d00be01ac35a86bd0e360c041bd803d00960b4201ec16d03fe01f4297844f08a6147434e803d023604740a081af0b2a04020d7c5951ddd050636a86db16963ba208ec6d50db63bcc7908b4a823723ec0fd94de82030a4436b86db1c2e3c1c19585c4807b1b5436d8e931d462d2c0028595007903ee02780c880bf008c00682b302b2131c0ad815306de36a46c88dad07e2076407d8d9d263203246c6803500bd03ee36a86db06561e5c59240c98dae1b6c1128254804700346da8159004501de3978ccc807b23ec74f4023801a008c0b68db480471ad435e837d12c1008607a8e28801b008436a86db004606bc00683a1069e00f41af836100ee036407d869b0192098c16e82e51da1032606c80611d5238ac0648ebd0106075c91b943e81f701dc06c800d0db61b541d0803d06c20d7c1a781af0046008448687cd0ea60a9496a80c904f61e2476340c98db21b6c715819b0f0637fc72481b70b2d01de00686db0daa0e8401e835f01920d3c0118e6d1cd20b7406e8262807b032436d86d5001a0e841a780230076056c0b2803d1cee37dc71281e301ea253491b875901f62434743829300ed03ee064800d0db61b540ad803d1c4a05946fb80f51cee078c76383a1069e1a6c06e8e8b094a01a201ec00d02b638e406c80231d8e088404186bd0d6a1b6c36a800d0742056c1c0806b02ca0d3c1c181af00760acc0eb811b1c1600f416f8df3023a243470d87cd05261d4c3aa88330f6a0a943c5849f168e25340a0823b047a04041d280fb2682170c0fa87d11c2e13fc3a2411d8106018434d8e1d094a4d7c983931725ae0ab49eb86511c1e051470a411b81b2008c763822101061af435a86db0daa00341d0815b070201ac1a781af010e00ec03080210dae03d40cd877f246e1d043ac840100e61104486864904da00cc02b867e819305ac00640698106146a01ec221069e1e0c3bf8785262e4a9c4128e0b06be2abc6ff400d804206bc00683011dd2055c36d86d5037a1b6404387190d6a1af438d86bb06f60df40f68699007a4acc10d92bd12521534239950708e2032201ec1ed03662422006cee9001a1c640d780210d6a1af436a86d90db606f42cf803d0b2e054c0db811b06f500f670880230daa1b6c774828f06562bca006cee9035e008c01d806d00421b5c35c86d50db21b6c18082b30d2606f41478b4b001a165c08e816f29f601a40a485350202110424f80770eaa1d743bc878b0f4a03742608481191e1154303869b0cbe00f41008a3313d228ac5168a37065610742659280807b37dc01e8e7a801b1b6c36a81bd069e2d2c011828f035e00ec03682b3034200340b781b707de390c71280dd0f910fbe147803b082a38840ea83ee882b075c1f7400d851e00ec36a86d902a6052c29a844100ee1d4c3aa92d50ef21e2c20a8e032556003443e4415869e0a3c01d82210f124aac6ff8df706de134470541af804608c438d82d0823b1b5436d893512720e4c4a040b582a60df201ec6d70db64aac195800d13ee51e408e4023807a3a6401184450829008e01e8de1007a3a6448a86db0046008438c86b90db21aec18082b3016a12743fb848509123c1440381a1128a0324707865f034e1a6c72b8f09226a14bc0d740b581ba1b5c36c805d01691fde0688eba819311e4a01847d019603240cb854e8b2f014c09c41af8dae1b6436d94e7121e189448d414580ae1b5c36c8144804f120c0d78651101a01e42304023804603640688e652632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d42c882eb201244348db9061091206d2175c2ed05d60bbc51c502f856601ec112826f069e1dc4762907305aa3ffe0ac902e85ab0b5417082db22023fcc60d816320a90b5684d82d51ffe441c0b18c1b20b1426e804910d02c6306c830502f80f61dc481790a105aa42a2817c07b0ee20b9c17082db213640bc8c940c78a8a12b40635039a3da12248114fcd87f23f3264bc0c30f4e0fa257ecafd05e2325a7fec4590f29399e6318c990aee31b257dc2f105ee2bea52ec6e31ccd12fe2508485097e1da63b48094945b020c03f80851ff91ca626c84fa889f1ca452e438d889e0e34631838f14590e361c6838b14cd2e063998a38889f282c5d88397170101ee9438225089e01ec83a804f02c605b481c831504dd422e37d908280f701ec56e5083862a0e641bd4c4d899e31320b9c02f02e541f638886d309c713942718032a0eb013c12a85ab29550af620582bc9d3f1b3474f50399f7640e2758cc1b20b90a5e14b8a9114720e4c9004b5d92ba25041c889948eaf3ac45ae45fb8eae311a2dac6fb044a24442fd818304aa16d41e38dcaa09b129425091f2a07308940c182551fef0f1c1a34fd7992a1cb464c42f59522278c17a8a3a9fa732049a98c949f9f12c42c7406983c601a27e6c0f925753f2e1fc92ba9f9313d49144fbf928a06142ef4fb58f621edc3e185cb089609ec2f54fb18926323a5aac663095e197a3dcce2f16aa1ee26b3cd6703ba075c0f190c69acf359c0ea81df2115359e841907c92ff0f0c167487b90f60efa4afc95f0b3d258e6b78d66876b07cc1da810e91c323844b1897e9def168c11b8ef69f4b15c42b78cac86ab0d547eb4f8783b607948474f7f86aa42da7bdc067009a5352550c9e5140208d411b8aa0855f476c157917c9b1f49cc6c74f79883e386a3dcc0390f71373e04182d5260d19a63348dce9ec3020c03f8ffa9e5b03640688fd89e571584352849901d23c8275bc63f1d6e2cf490e4f2583ea12b493c802f1c9d3c8624c83070929347626781751a393c7e34d94829e1b4f543188f0985861a92783c4af25693c161e593e09def183c2e54ef387223cb20dfc321037d0eb60ba83ac9da30eb4761cec31ca13b3e16485df1c02198a765c51927652fd61028bf49d8b03ac0aa4ebd8c6a4baa496c7310e6e24b249acebd07260e5c49a4ebd92820bdc4e94eb79d6e176275dc02f003a04e275bcda304961782757cb3d282118ae49c862b13253a5e5c8872b171d238647089639d2e258c4cb4ead8e5651824b1c3d712c53aa628c8ea38a3e4ec2587d47f161d3a7e0898856875f1f8c1d74e9da8c2362a1d6c3d107593a5e1e983d112e53a4e3978c489d171b3c5664e87a34e1a548e3490b8622242a741c39327a539ee26e91350436160c2a74e7785c60b7c8b34d7b89e23b3c6bd43339d9e0cca0f6c4170fed06de0db81ec9cdb042c27f4e69949e154a733c6e50dbe2eca732c5251cc714ac9d84e61a6923242097cb191aa5048e091812f0065397e10d816e8bd31b9c2f44e5d85ae398272bc46b295d39461c58fca9c93020ca614817805a205a0bdc1df02f5390e02781828bfb18dc2fe413da5a204f271dc5572a0d38de06894b08dbb1be436e4e2f834652220e4c701039138ae03f8fc89c4f019c9324e25895a524a710c32128dd38760eb8e62902f006440b49e5865227924afc55712bd386e2ad945e9c2f1c4494441c98dbe072269ec31f1a7938563278cde995f188c9e24ca9995232d42b98cae90671524419413f83ba04fa21cc057080a123c21c4e0f8a9248ba4bbc6c312ed377e2d1860b1bbd382e31386f10b46381e13085ea9c071bbca664dff84e24a1c6fec5b10bb5377e6ef92449bf709b41174df79bbe4d826f9c5a3285937c60f992c49bdf10746ef93cc9bd71b647134de98c7e1a926f2c5610b3d377e76288189baf186c6e9c2612315361608b84f096b301148a24b21886a10ec02b922693f72d649ec89fb072e2c82334c6691b0219c46c246698cd219b46bf4dcf9b06362c3338d888937156c23584230935373603f806101a24c9a6e5c399293204b493445e98b5219c42f44dc798b2045c4cb4dc1878a1fd26d8c10b064d36b62138dc88cbb1a3c32e4daba99e1a926c8c083265d23c602d88f08b2716ac2c94d8d8c7a176a6bdc31106652b361f2837c956f2b3455b4d3b8736262268ec459253a194a658c175075902f618a80bc994f0c4c4304c79a4d22624096818298331e2436694a0982b0f6c33148ff8a3e0e820bec8ff02f9302e898914706ae424a602c44f08692f9e3968a9497cb1b3c190831f28212e1e1888f1e96e716b43c44b718be609d25b7c4270bc1294e3058e3a90fb12b443e4a4f832e06740fa854c9137226c5278a5296cb023415b82ba949f293c44d841714892d1e02d88789137226c5274b1381ce02b2579c11726752ba602b8878956b18fc2ed4aaf87a20f5c61b4aad8176030c10d4aa58c0e176c30447e7883a4a02083c10727450eae32a87e707552a8e18a82bd28752a761e3824918f128be08181989437286c2b28a2f0a563402517ca1b145e14ac6534a41873649a2517ca1b0abe12dc2958d7094371c042af93b093d737ac1a549e189ca138c90849618db651cc0e086d292932dac5c049298cc60b4425792b8920b2c646b848ff920a0a1c47f417d920a) (ReplayFast.packedGroup 6 0x48c402a82549f830c740fa83be9f6b07cc443495b92b630c27bfc4cf0ecd3dce1539368997b0c3c52948e391c632f23f4c459099e05d43f4853e8ee7536c36c8567078a1dca7a9c17524093ce6098868a9b330a9c6cc4f03866e0fba77dcefb090a120c8064efba39612248084ed18906122479c4eb7a146424c1468f529d634f043f24eaf9aea0df2416c3cb105928be0cc8a2f12421d023d9c0e901591ca677d8ef6853308d460182f110861ecc14c42ef85de1ca2752c2ef20f9138e17784e29d3f0bbc74f444f85de113a091c2ef02453a861778eb69b1f0bbc6c74e8985de3aba6e5c2ef1b9536ae1778daa982b0bbc60a4a9d85de2a725f2c2ef17c9278617789e0820f0bbc083485785de215a73fc2ef28792586177896095470bbc55148bf85de22fa1f7c2ef07dd118e17784629cbb0bbc7504e4385de542a714c2ef2a11384e17794849b470bbc6d14df785de4e026f3c2ef2739376617790e09bab0bbca394d7585de49ca67ec2ef25cd209e177882690e30bbc4384cd785de4872667c2ef1d49330e1778f0291f70bbc47d4cc185de48b2417c2ef105d31161779210819b0bbc066403385de00ca26cc2ef09b1136e17784da9867213c42342ed8db60bb2606c563078a1d249e485c09817132c37685a31e3902f605e893e95ab02b407486a09533309c9e68c2a94fb1b6c1e493c894932b9c2a84a479bb22ae2522c1291c79256e39e8cb692b305d47684935817a3b7a496cc03046a0bc405ec0bd108523a6312860b148d238e30c8a448753169422c84cd083a3ff49e68f1d10320ea49d448cb88b2384a3cac4570f2922ce01693e291130bbca5081951b6611bc60a866111f60264455488199ae198a432c0af24060154335483d994a3a2466148378da60f6e17783da826720dc72e412585de04cc092482d814a0b421aacc0b06aa424484a44d5849213523fec24905a51f3e8c78357217d1f167b385951f311dce9e4882c8ed3106c2d18df68ecf183c98047638c1e4c4a34bc55727911a562ac8dd48c5714dc23b462187960b2a30fc3cb014a0b4a2fbc129212d16d62ab859e85df1dcc49682ee898f52b4859435384fe3dca1a8c35306a2426225dcf7f23050bbe177872b11d10bbe3b988e285db0f0490342eb85d60bb46ba8627198d0bb630d860f19850bae5258a7f0c1a2a1a16dc6cf0d8a1b2c3689486823304647d642b78b46189c7da42998c1e47ea14bc5b1044a176a105c3110fa64a444ac8860830715a424e415195aa2a620a5c4bb053206a40d18fc4819306940bd40bd8f8a083a04ac095149222cc660862f14f9025604a8ccf11022a4204ac61f11661884525407ba17e44b48128c1b20f5019e15a8fde807f089403d826f250e00fc1cc8067012a02ce0b19096812b013c03e92832115019e033804f044a032403d877100fa03040598de7017609bc94385f7007e0c5422786fb20fa17cc0a884c70bb2512201fc0b3250e17cc112826f270a013c112807b250e1dc412a824f20e600fc15b809518661ccc61a40958e6e1cec667403f82da019c0278225019201ec137807d01764a1c05985f70ee203046f382550be641d404a824f20e625fc01f4095884a222201fc22500f641cc3b8804f00fa4a1c059824f04aa17cc83a82b700ce032413780bb0df617dc0608de702960a5c0278255049e0acc1a7807d019e02fc3b88ec520e6082c01f80bd0306444a01fd08f222a3f6c01f82db012a1d8c64492a507d2447216dc481090a22e489542d58ed2130a105c04f049e0acc1a79073041642b460d900e8417013c12782b304aa0d3c03e80cf01761dc4762907300ce082c0c180bd817a4292105c34f0416164425e84b70a6a113c9398423188a1cdc67e420b841603d460d8fcb200d082e8538fc307f206a41058c0c852f089403d90730ee2013c03e92870166093c12a85f320ea0adc03380c904de02ec37d85f70182379c0a5834f019e3b1414b81711d52058c29a82d50b224104833902b1f9a417a16ac1c711be418c82e8b5d126a18aa14bc22500f61dc4027807d250e02cc2f99075019209bc05d86fb0bee03046f3829700ce10241f786d31ef6044481a4297a0e61dc4027807d049e095483a82b70176019c9398405052d0ade78682ce852f013c03e80c11195060e34b829682970db40a5907d098d02ce0b182d5009e01ec839822504de01f4059834f019e3b140c18fd920463ef40eb84a501ea3d84714418385aa02cc027807b00fa4a1c03380bb044a09bc2da85ef0df60d3c0678ec5019201fc0c1903f225239fc07a84a51c52078c0f2911905b644920c1c2d500c6013c03d9073044a09bc3b8807d250e019c05d85b5030602cc1a780cf03ae0bac83c906d20ba129424480430ffa0adc82b42eb83ae01fc07a8c111c52129481c42db86d241f4227883e830708942eb818304aa0f1c16742d580f61dc416a815921490b5603d907305aa05647e082b721390b56059804f00f601f40678ec520e6056485e908d1f82058c0b68695205242b460683f90f9e1d9a05ed10b200a058c75840b39ffe019c0278225019201ec03e9287017609bc2da85ef0df640bc4ad831520fa390472185d718aa18cc05f87711d8a41cc09d908b259e181405e84d90efa02cc17082db21b23fcc8809195034a20f443240b381660d3c83982d502c6)) (q (ReplayFast.packedGroup 6 0x1c14435886f0fa620543e185e9075e312a2f4d30d248a104462a85e9293e43544f445e9927217a44c743af875e2c5a55ccab918631cac85b4ab9a0b24ecc54c86e50c5e260c55c883b1af22f7e2978bda9577316c6264a998a4a4eca4f3c6cf1131261e62990d314550ebea4f898683974ecc10a8563075e0e0c4f38129079207440e58e4502de14bc83949e793ce0eba4d8c4231ba922d67368c45104d0ebe9d983af0a5e17047424861902a132c43085a918624ffc62145c18e0200421d7d3b30ac60854372862f075e17044d883c903964024382886b1076205445a83c90db60bb46f2915507ce3c9400749b1875e18bc9d982150b8214bc372870510d620ec40a88b51c7a1f4c4d848b589d2310492e8a988b831b943178115025214bc382886b10761f4c77c8b1d24ba2c421d7d3b30ac60854372862f18be22d41e481cb02e214bc64e852518a217043828bdf157621ac18983ae916b18bc9d986e518be14bc64e870510d61f4c29288b4993b085471e8525193a36bc6284c5f825604a46288b1529b228aa620cc5118be30bc9ff8c409b5f30e46d78c2896df18fc5b74e1b8846386a883c2370d6544062448206a1ff4e9400846ab865a1aac38250f39baa0d12878c2452835187e90b861ea1c3075442d45e984c217a44cb50d984c231ca86bc4251ba9435658f90d38b52381a808c7110aae1f2254bc281234d26c654b8a33158626c458e4a979dbe1fce3f98081046a2a5a55dcbdf054e2aea6d0c72b189122d66288abb1b422c523a6c6db1169049e6dc842f024e1d321b6d03d180e2cf42f0843306d93f061f18fc091c71c4492c42eb91c60baa011c225004522061e188809f93101c7e44e578ab6395a40bc02f102d39b62d7901086d70dac736404ba616006486787170e2a1c4c388804b009a518a494c9290cbd431e0309296804f12840134df78e2637da551c6db1545390e0438e429bb718cc6ed4b6585d22d9216cc0df05b1008e00d802286ff4dac1bf50c38c7e2f92714c8951c51379e9b58de69f8f1cac30b4d77a05e11e40658e191aed10f6204805b087938fe9ea8e8c89eb1b4c20484f5245531366268c4a9ae70b1471f49ada48a26b23b9c7130ee5349692d8e331a41298e0c9903e89ab0f1c26a411d823a330a11dccdf0aa106ce0d9823a85b71af416d49258406298a436cd731f8e2494861457190da15c469250bf8d9e0c6418d8dc999ae372230cc6190c16189451a4f53899a3d4a85ecba517f731241e88bfa824b04941a5462fa01218ba85bd2fd147a0e3c5c850b382ea4fe226dd40d09b542b62658500a1531cdc853c72b1721429618788089ee70c4c7b9448b8f76122a404c11710111a8e098874088870b14351401f803e110c7d350a38fa21f74923462f9ffe18bc5ed4cad8e6232b2199c30f06652a3e2ab8e6894e729cc5474a0194021cbc4fa50a187861c4c08e82cb059e1af43a48e4aa13b1cbc5c950798dae175483c509b87964832808c4230bb13fce04f84989c9f04341bd48f9884a23e2667c15f0b3d04f609e8e84953b15dc92741278b5e16c409348f98b5610cc80848b58792455230bc7370f264df209ed3b30a5e04f20fec55703f904f69d9852502790db60938a9c83fb16042cf413d8e023fcc00893b30c0e04f40e086171fe6181c6df8c550b56490c45a8df903fa1a921b4c21102dd07f67f9860712221a149ea86fb25be1b5c9ac800506020b0c66181fd06d2333c47d8e5b0e2a167a0fec6fb25be003c726920d06da155c0ce85990b3a07f20e0c6d70d3a1a942b081c111f212bc8a28d9f05864f2247cd22711f231ae163920683831a7436b8c5527aa1a147868423240e393c0e0413d8e023fcc00893b30c2e1b5c00286070df631549ea805d18d600bc2118407080a49f4901935925be2a8c01f800f258604f2635cc5527aa01742d586fb0dae00143038601116a35d4136869d0d4a3cac75286810d0a48fc63550999c6a451284ac28901214246002860719ae368c2ec508f8d064ad2845c735169541f60a48376a0f700fc96f48b58bb222d42ed507989e61b4a424c6cf109141b6367906c90931b044245075800a181c413c5e10846209a836d2b70bb541862b78d64a0bf1dc4352505d848a372a424cdff06f9185e39586171091393e38987151c9e0fa43528499058a4b02820c69d20823caa606c7131819416639b930885db1c4c17650578e56323282ac69d10623caa820c665252940fe2718554a073155c38f4cafa7e627da30ccc7d0c3228ca129c031003a094a474c8e9195d40d641283e49aef221c256902e995f2a0430c8d7691d3182c3128a8891c732bc4748caf11c540be26b85590aa739a40818552a0571b342a65029817e5062812c6810d39408e36c871109ae1b4a808c6d909b2384a804c70101e51e5e3808796a00f0f8c0664fff8e563ff639b8a3c9fe71cac39b8a3d0c4a3212093c137024d3f6e2ad88ab0a9a02642714ae9892a2ba424c4127824e00ca69fc3211a7d3f66118929089db051c01943338996045c19984ec905f0f1c18a941d073220bc1a24fcd8786514226fc4df1cfd3f2e3988cd299572f6ca2a4bf5995215c42bb8caa97b71cac39b8c36839b02942b481cc955f15843e44205840a2dec1028aaf17b508165fa83d1040a2e627e1c3130fd30a9c3f44255859e) (q (ReplayFast.packedGroup 6 0x3a7a402c6cd13c2177a3f2c4cd1351199e0e594e2875b0eb45e68b7712e22e8c5dc860f02ea412ca7c43ad8b4a34c433389d3062625644028c8b0fca0eb24e9cc170c1e21624acc3130b52329c40287df105639446368f531329199e5fc89a119ee311c4ac8ce08c2b072c698876f1522272467185a90c2a2ec45bb897117aa2e8c68e8bb88c2b16a461083130cce201430a89d299c7463c6c0466784c216a467188050cce274e3f289d29523072c5484d5784e628fca684d319a622ec43768bcc9a631bbc3788d309a0b540c219866a9883320c51d8d0518ad2f461228c409393072c5e88c911392273a682cd051591344e3d987e897fb2ff44a04adf95be278a682cb8f1916318c5f783130dde168c93a8c0290db05b44364c419b463722607c1cb1aad2ff654689e31446295c1538af1811e3fea56fca6b151a25045338a1514463f0c52b49c995be30724beca6b14be25046208a228fd326cc4d089af12fa27244b889cf1a0611643768e9c8f672acc1788bfd0f662bc41898adf23fe3b0c3f44af1972e2e8c5dc8bd1082e42ca56fcd4b12b235fa3d9cc1716ee303c5fc8c1d04c2116404791750f663fba559c9e315532aa45788ab312aa256456f4bfd9a0a2ea46898a5f12b22ff274ec5a91ee539be6a7916b07f24c926a7ce6f1f2102861e4834b0ad20f24367831b2262198c050846f28c532c600a85de98432fbc39d8c2093a7274c6108e9d17aa32c46a74dd58d9e375421885de9a8b1a5c9d84af795ee4c32678c531267d20f6678883c8fd31fa460b43ad982e27246a283ad179940be817873b0e7a35623f4c9c91a62351467b87e915e140be6388739190135de6bb8ceb205d46565648995171e311c6318bef18da3f0c648518f8e76322a68ec6671a3945f6369865b1cd145dea808053116d00562048014a2e748848b8cad9014d45be380872b0e6e4ee47068459189137c66f883768f07325c3c1465f917e197a207c4e3081d45b604580bb1e412c661ed8b19006541f641f858f11f641f2611d2f124ce153a47bcc2311ed319e01984751829308e3668e74913f107495643d18e66308a1d5c1cb03122b246458c91171e32641d58bee82830f4444f8140938b2714633516b84ba3daa8b3cccb193e11646594e6b8aba39aa8b2cbf106262e422e3c41d2736171a89bc3b707d6435e1db81f32475405e0c48eb2888f111c8f04bdd9d661eaa223d1dd088e3e7a5b3cb6704092df63988c7296cf06dc0d9913703621da40cf44338866435a1ebcb6707ae0f545ee4b6796ce0f4c5be49b1886226c264ec71d0939304e46f88e097c346748a982b9202d2dae68b8d130ce2346a4a4cd17193a2ff2482c5e522fd16e62dc8b1887a3304c63d83d11789067e0cf894907ae2dac5f045718ae224128b0c4491f55455664587311b05450e3959452881f11d42074d0fa9fe0b2a678d14319e2343a662d05922652dfe0e5913296d34fd43988ac9011e311a0d8c1b116fe0f4c1ea8b68985f33143988c2e99e3105c20d8cf0a287106420d8cd499bb22b415388d0987716743e445c38aaa4d442e14b9b99ba2e6c1ea8c3aa0731c4481c51399d664fd289bc1b30c1a06da89acdd90cc544c63678b191ba944be23a8a8e8fcf13343f34b1988da198a1d5c313054e19c41d545718ae2351c2b78d32920b15c46b2412f96322414097856f1a7144b6839834d05a6013490d512b8dea1c3265dc7150e221c3c007944519753ca62eb86488b1309fc992425983aa075c2c482590ced142628486d29133226412486cf0bb521b64368f289af335e45464ef980ba3be2837d1dd088a3e7a270c8fb0d41137e27084df006539be22291b4807b00f4737906ea24b00bc21d4a55a24a12dc25e8a54a24b29d425c8a50a173278c3138aea90db052c13d886c9d9742e42228f5499b7336c680857719c12e565ca8b9884ff3c9413f8ecb1f2144368bd85e523ad43563358dd910e92f9e86294830c912a465f38a90a1a71d6432f4fbd8cbe198404583da9f4b016c21d4f259cb63e0a77cd437087532ee24e847a99530a541478285225d2e563968b9497eb2fd46548fa519750dae1b5816e9d970a1472dc4452309395e01c80371f79046606c8208803f007c08c4e55899e395226dc6cd0d86136a719d1f923e219448d14dafa2e247526bcca5708b229aa650c7a9102532761538ad698bf26f439689be98b7021c045849698a7106c4ce936093d31c444f44a598e562962628c31d1cae35d2626ce5b10ae384a0c6c18d0065072e0e590a885df0bbca334c4b8aca1b6410b4c438d5a13ba177c24b05dd072e0e58ca093d7496c1018115082227aa0e5cecb039531060ba937e957314bc0084a4599861a824f4c6d725d1279e38892e8930f3a8400841cb8e6e072a430c2151489195e38e94668bd341cc5ce82d2875f092481e83c70eee0d14210842d1ba9072e742872b216e1cac54c93b315720ebc29781cb0dca18bc38285e918ca21ac42788150e561b943178701261a132c9228e330822045462a8bdb130e21841769221150648fc22b86a10cca194c32b85a929952186435881527fe21bc3e18861188628a43578e06930f177c3a085a1194e2fc22f4c24927aa3194124886f0f8621ac40a86e5130e49147198411022a279c2ef43af8e0206f455c93b303961b9431787010a4a) (ReplayFast.packedGroup 6 0x34a4f5c0e91c850d9e1b38380915f08e465e484f8cc62d5423b47b3877216323c1c41d0b9d1a562398cde8b8302240458550875b0eb42e046538d8234fc6d145c18b8214bc4f586528b833a142e08ab28ca71c0432993b08393072438244bf81ae12fa329c7011d1a1e0c559862f0e02004434a87b30c7e108421685a10b621a748a28665096248cc96e851503921c14435916f109e194c7064783956616b43808782912728d41ca8b1e8e4b3a0c392488d91260e5c1c9888c912722bc1ca889295b716b4331908f29052ace54c8ab301421e5a56ac4cf28ed2b4e3958c58956702843178ab2956b371c5934ab38e022aa69d5930d0d524df2548ccdf0799297639b8b23072a2e02515c08f08b237724f5c0a10e02422a422c84515f63dda4f4c6cd0d8e3a2a4ead3cb1f7d272648394a30a9d141e283859e93530c7c6fd492d8b1a12c435048499092176a494c3cb13d11aa608b86a9271e1c123ddc7bb280d0b5606b82d491d30f0c494486d87ae33fa41bc71d05a51fa6a808057116d1be637c8df68d0f451c8bc8277234d10ce350834b8422086445f4339889a14d2050c0a1207a0d2c36785df0672108c6ea433986960c54050903d0d9e177c2198e85217e072c2ed86cb0dae4f5436886c5292a0f1c34383391d3644b46db869b0e561fa2343c701276202841e3834d070640443958e8527aa1c041a58315271218bc382886b102a028481e86cf0bbe10cc1e3868713d64ee2343c73718b10d2e05083c7068a05941a543198b5e2ee209bc3991311028638086d706320f247208129026e1d041a581cb15220494365831b0cd6367c0508cd70d2a198c325871f0aba520c34392b48f073a3434acab5002104961e486cf0b5e16c409244f584da1f54937814907d10c6618c83ada7aa3a1218cc72b06310d665ce93eb04450c66380831907321a2c1d685df13120d64481870127620724208871d199e15b439b8c59249e3192056c0ad258e2b521d6c5b10b5e0e643458bb907fe1e0a148c29114550d6679c831986321d040b2877486331c0409b80f3024e18bc0e5866b08221cac39b8fff21523a3498690b722ca1b949ea8705191a21ac437886904c220543e187dd06b213ac3568e07036504dea8181ca81e7240c09b831901e6095c34a8b690e620eb457b8c82888f155c2a740f3826e06241f3831901e61b3c2ef920316d240621d5ccd5011e2b5a18cc13713aa340457f808f063235f427a83ab1a3610741d6c3e703123f8490191528757326429293ae863304dc07983190d9e27546808aff011e2a545ec83e70312326439d8d8b27aa177c1398d83240609847f54137826e095c223872b14ba23a485b9059261a1cdc1d6413781e604dc0e5866b1b3e181c61884110e562974382886b102a4c3439b924518c904de68281ca81e704dc00c80af10da0f9c0c48837026e006443682571d1a00bc9ea92410b4216b41d580f303120f9c05784370e62340457f8d1b19a6105c5f0486d839610f412b8137125a04844368348925b04dc0e58257005e00642d6866b1b3e4904921863521a520de41b869516d23f8241bc9d51a022bfc27a808f1fc11fa685b88a51ff904de09b83e704ae38fc223818927621a542978435107a454a34ac4f50e6228ec5ea8ac889eb35f49c18afe888f072c21ed0c51d190eb65238c48826f1b6c37f83ad0e22111c09b84f5087a1a541f38b7f039624b40c48c41261a201420e91530e6208d457f46958db6111c37f83ad026e1c4427a843d0d2a31043f4880507162cc2402c73115291fa60c483e70db64ec434b833f0a5e20f48df469598620f9ca6988050d2a3f1c80546958db60cfc6a244f58dfe0eb422381370db60f9c27a81cb031220dc439812d15a513d637f83ad088e1c4436d85ad0cd6367c22684f4826f1c4436d813720460f6c6bb4447875a0d2c1a486950fd20f9c4d4818901e610d422349a9875a0d2c1a486950fd221b61f3886d100a03cc223ccab0c9205b42234805836e06c4402872b083a42f2436c0f3086920160db81b3033e377c0d847e9a7620eb41a583490d2a0f9c37f86db0fd2072c0c4883710e62b4c139801d28122a3c402920317fa072c0c483e710da065c96089a9087e3bac56d49a9a32644f413b916890db05ac43693e0906f0c1434482f50cd246ca3f4c3490e221bfc36d88650b5a1b4c331854b07ce05ac60991388d2b1c7438886ff0db6149434a902309ae14a42048c1722fa35b45f3869c8c2b1c3c41b43ad8c2a26a437f86db0fd204b41d6870f07b630823f4c13113511ece31f85e08c2b26a437f86db026227240e58615232a2b7c4398ab3209209cc3f487b31bd218fc84c49c98e1e2fe24d4d3b11352149455443ad83962dfc986876f15be0eb44e44aa987ce14bc175864916ce47824d4c34b0e2e1bfc36d89a90a5e14946588bf910e610340e58273232a2b7c6898aa8992b0bc48c94c218da6139c675866293530d2c38b86ff0db614945fc861485eb26a417a4bf98b5a32c2551c4e315452b4e6d18ea4925b2b4c67b8cf914ae311c4968bf8982f1ffc7348197019611e257dc8451f0609dc7c849a995f6325457d89a897ab08d46414bb9824204b40194bb1882e4072517c317078248ec86b8a2e96ef311c648845918d92a461e4831921e1274e02a8d7293530bcc56449598d9e)))) (q (q (ReplayFast.packedGroup 6 0x34c666805915ae2a4c0698ccd00b2149459a80d300b21cc48a18a3b046e314c28c8d1096531cc451d4ad78e62450c3138a3a959b034c7464ab7907a10d48ad4a9381a64ec24f1c9e307222b2253ac11714bd29c656b811712a9034e29880d28ed31da451cca930e6228e23b4c72d0e7628f2069c0d307061da426883c7026e4cfc530c6f71fca054c18a8a608ed314cc3b448fd98f60e4453c47698dee0e0c295933f1fca1c3428f860714ea23f43b48a7116520e446164a71883629c459c8b4505174d84376828a94e3106c1c88c7318ba296e77b939926c11da65388a650ed2290a47ec8fd14b529d60248aa304d24d941c186f70e1a181c28f839114ea2f52551c52b1a1529d611b8c5291fb2ccc1c88c4e8c3b2a8c53a42b796461872069c53301a64e14303852b0a3e2f7c5b480491a16314c3988d2c851f4d84145c2b71031034e1c18b550a56390418a86f70daa16fc11889890eea36f438b8b470a3e057c0a9816321060df447e92c31e364bc499f8fe5159a09c4459853707c208d4145828f156e3cc47b28f8f1ea23d7420c80f901a52d565aa852b0a3e0e0c37b870d0c0e2e045bf8bdf80921cf46858c5317ab1cbc6324b8184d2290c52d8c5314c92dfe5b4839116522ce46298b3296d330b46278c5318b92d9e321870c96ab16fc0f5873d02a12cc637b86d5206a0dda14ad045052a3d021a9c28b051e3d0a13cc27919520d4c7b84279851609e41478f7c96471ce4551c72d14f124f6397893c92ef15fc2338a4888d303042348f2091b323641bb89771845214e4298a52943b116450e831127552a668aa8afb15462a648a14afba9c2318a551ccd31a72360c54cc60d18a5291e18e9470921b1b9c2b9924e9207340420e8d1a919314c474647f3828e37c40df46df813a119202cc7011206016409e87010e561cdc9d88fff18ca2b2c11a8525261a314c5ef44ed89ea3132120c6df27cd07ae2df87f280b33ae49d98797078e0e0c4c486db119204f402c852f1d0a481c352877108b501660f5813d11921e5c1c184d1078e2624120805915f64eca0f5c13d11921e5c1c184d1078e26241208059105e2a6438090091d0a0af4395873717b64c346328c8d148e377a083c711154501660908059062a1b6c0f5890d020e39fc01f845a84db1bec6ba89df06f609b4276461d8c3a2a4a4fcd0730939224e4498393072e27e252ccd3f006523269d985190f2e0f1c09b8231070613440988115276604f48088b231662232452c4b319d0a2c8c9d9879720220f1c09b8231070613440988115027a20bc52c82bd8e1e0af46044b23a7661c042df852f0c912bee80882310262045452ccafb0e56296257dc70110321ec476f8e0c94c34a1c1be41618be6085c0b04a599a4a31641cb8a6093e70e5c4f941618df605843ea4a478836106461c49eb802e00ac21d8ebe93cb032c348436982920da2476d07d1bc9238e2b08e751c760332457c05108751ebe45f869c8f53058c0b48e3c8ecf4ef493b41dd83ba42040f290e683bb07740f090ae8c4716540a846198e562792305c031274d0a7661887011d1a1c0431181cb0e1e1864305872b0e6e3ffc85493b1155e43145658235191a1aec2d1826110721ebc14e87a905d233a457d46bb991a28f46018aca8c471c0474686bb0c17182c31181cb0e561cdc3b38bda91130ba435247679236323235dc6bb1d09028e1e1940b116e16e404380a319fa379c9df89ea8d771c049d888890c32072c38085bf0ac2064435d90c527121d9c7548521115e19949dc872b0e6e32348b28c650b4639523b3c6190396222486281910e024ee498693ab0e561cdc85484cd147a1d9c64646bb8786085c35e913683233c8c2b0846f0d76492424c8057013e0b1c3508c19182a064445f48af8c921a72444c1cb0e56431445745b38b661e2235dc55b08de238c35d86b90a9a34dc79f81f51fe622fa372c66519e51896237866311021b3444446198b7e186230ec72f14e9186638093b111da1b9430e86230c4a1862372c52521521b9439590b70e02291c9864999805e0662351d491133111cea058473001a1a5a239c4732a021b3c00e884e81e70eb4079905880bf15dc02f40f38d4603cc6d0839714b103ce9d9872b0d4603cc5988f3916452cc639b872b0d460e0c079813d0e022c8c4c48519261a319451e83c7083a4f3498e8aca96471c046664a53883a13ba351c6a311db1cdc6d04473916e54041de9471281627ac00c81f3033252fc5aa857f08e640aa3a0c08f24251a8e35180f30e6e1cac7ff8399026e24541e380af1f8e2b2c11a8fde8d471c0412b80f3027a1cac38090ef0e6e4c346e3841d147a08dc98a40f39ffe03cc1c790a881e71cdc6d08737214e3ffc31287010e5603cc1948237061e2bdc1d0914f14a61f5c3d885cf08322f6c7468639191903ce3808fff0e56265c85386e5164e4ec4079852f186d03ce0e586250e1e110420c80f3078e37ac5238c5881e723b41d687010f2603cc56587410d4608d4a6984351fc5186639b81cb0e0218647e9891b144d22be380873721524eac64688af15952bee3078df295ef0e1c8834adf870a441a4d4c5b713510db6124836c8ffb0f1c3fe4ab3817e4282531c0bb1fb513062d68ece8807038426040278806009a392c0c314c51146228907a8bf71c942fd40d383aa) (ReplayFast.packedGroup 6 0x311c4ca8c6315922ddc1a9412783fe0e0c4c4871d05ea0284117834b024e04b40908da30bbe10449d88ccf0ada0454986845308d2204c2784469903e1cc469c930f1b05114e3518c62845f0bd40ff831507060d24122824d07e20da484b834b0a5e114c1178ac708d204f4276840f8e56103a276c1ff062a0e0c17a834b07e2114c1178349048a09342928369212e14bc2348ac70bae13b41cb85458e56141662c8997186e1e4c5d88c4889db07fc18a838305ea0d2c1f88453045e0d24122824d06d2425c2978fff08d31494986846904e236fc1b286531bf21764a2c841124862a3c3b784eb27ba4fd470693b914562062234cac70bae102ea2c84690816334a234d14308174f749fa808f176108be18a834706920934122909706d24a1c11785d710ae22d482a86c316e61fca117c71d150648848b8840b247e2dcc23485b9045e1a82229c34b1d190fc61a593b0872b114c99e85d886d30f1c124898886970bd40ff94dd19e10d061a0834b22650bd602c82f519890d2e1cb930886832a043958a7e85eb14c417a41ff80ee14bc0ff430b8d8227a20ffc0770a6207fc02c8369069507fe0ff851900ed07fe02c80770a620d2c18585ab068207fc36b88c909da4f5462a8631199a092c0e085250bf6490c21b8723117236fc9ff93591812204c54789fb24aa2b94301430b80ee146403b853106160d040ff805906961b5c1c188c90dda0e5439184cb07e2181c09e861b11262d744ff8411022e3614409881f0a0a04ec42482311af6288c10b872d19990fc627680770a620d0446483950e460c2c376805906961b5c0ff8ccd0e5a085c1f885450bf6105c942924e8a8b0d0437687230e5a1b5c6f2856d261e208c3e1898d13f64f24260854524411cb62b085570bf6180c20b8a9c87e301dc10c82110a62333418586ed07060fc42fd93ff10321f0c1f4898d02ae27ec5b6865e87e301dc10881ff0a620fa410c8ccd06161bb41c181570b362db41bb865f13f6263442587ef28d2180c524897707e22912276c0770a621d5c3968ccc872b149403b434b872a13b203bc34b00ee2d2a177c8050ace04ac1774893967a09c4449493d9c464ec2464d47b28f91c8e9e18b348c07180c391468d8d1a4e32449c5d90b5e2322185c8930616322a3abca5d0ead23b649e894290af108c2188856919317642f086c104962962229c45302dd209e59e80330496209a459ca552665215e01982711a7d214e7d5844523d120162d882430bbd1eee366934d09b1185e72786d28c2b15bc29d41ff8f2e07fa301c603072627ca207c617204107fe0ff8615081e14c41b4cab91d190d4e9ff84170f7507fe0ff8615087a0d4a0ffc40f0a3207fa1a9c8c9081d07fe207853103fe14bc1a0947d16ba0da429285fb06a62cd22dad2c11c6a163a1a9cccd27fe204c9d5915506a6207ca34856d0b6a503a1b4d47d16ba3794292856d166a0d4e26593ab06a645520ffc615081e14c4746821906d20e0c4028b130bf60c0c2988b5d011e07fca3e8ccd1bd20d042928b351652105c42984cb2431214e08d82f12009201610c83030432158479082110d424de472e806b02ae0dda3eaca67152a295c535805f1519008e6ff9085004609c2351c629249d19162d688732482177c01791348c2b103c02c853109d918261fe92188a8b104492744ed94fe2d3c1c88c8286830d045258b2d072230d2268c5ad21a50e566578397072a2c72227cc330ca910f637d8c550c624f5496f805d2935103e1a593b0881701549fd43f193ca01aa1edd16123e90da64f18a9e86a749ac08b8ed486970e0c17a8e23267d0bd602c9374857b18cc38642958bb2176c02e844e84db013c0ac8eae84a715a457c416186a60a52069c423086235d205ad02f00b302d402c80d31d91041e3d388d1126226244738c97078e0f4c35188ac816b2a4c28c8ad71c822a4c18a80d30db601641c180b504a613441e3882f022a04840968131131200c411881070ede2b3415e8161261a383442993dc82c3158417a923f0d4a05843504253816a2a4c56b831501a601642df83830696094c9348c7902a61f52129c5bf087a08c472083c10a5e094c56394390a4a16fc41e9459261a2bec9fa8e0d27ba39e404788411ff21fb421f93ff2285094e29783430782149438e8253209e12744fc805506d20fa4136434b81a62b5c02c83830b7e2a4c05a83150db626243ba8dbd1e72245438b812109da313442b8033020e101c20586630cd214bc541883d0696455c89f8b770e6210fa1a5c23528b10bd69038ccf0e22119205ac0b51526034c02c82310a4a14bc54c930c845f23b423b40b59526034c56b80590b7e0e0c4c48dbd078e02d417a871d045e1a8434884b1199d08be71a852f0c92451205ac38315ae2a4c05a834b122a36f409083db13121c7418a8fbd0cc608bc6ec84af0066103c83e8cce86972b5c48a83831b7a04841ed8989078e3ce47208a9301a601642df837104e23ef40188759069614bc32482eb1f4a1514a69883d156e467c80f912123be0ae41f88ac88a8b488469586a4816b36f40908989122a3ce418a86db0c2a02d41ed871d04e23ef433188b30eb215141b7c34b0b3d0bd6304864505ea0c141b74669900a28ea1b7c6890cd106ae1b781aa8cd319a48de4b33914622c41c888e695af034c9d58a930a5e)) (q (ReplayFast.packedGroup 6 0x3aa437f419b801601fc2eb863d0336030423b847b016e0e8431e81bd0c7e00440dc889700e603ea0f1d27d27a211da0dcd32528a9066e03f800b0c7e05542eb86310c7a0e840de9325172e334c5258c35198e0f54a36407f801618f431f8011075a4124335807f0fd20e840de80fb8312470203fd0490cd64f4495a40738786520c34d82ce8017022c9ca800b08fa11dc06080cb0f5d002e3528711272a022c36b800b0a964f6c0398c550b560174709928b00fe1a042ff407f88f212bc2ff407385364f6c94389d30016150c2a587d50ef61c449ca808b0d261b5c03992dd031e03ec62280b511aa38d423c85ad06ca197c369925308e21c7c06781b900fe066c0f188ff0729078e29986fe83371b5c38881ff0da502d61258243006501ce9ed800b0a861f543888073058621749d8407385364f6c00585430e2201cc9609395016a0d940cd40b5a72a078c60081971c3202d20f1c967033738d423c40b593b2175436b871f24a60cf41ca407385364f6c94389d30016150c2a587d50ef61c449ca808b0d261b5c1d193cf032631144a28cdf1c2a235434a85ad12ce033423886d31bf201746ec9253019e110410e807f0a3a14cc37f834f016a01cc3a9875d0f6a0a943d282b10336414c83b909520d5066e07a82dd033625340f1911a85634234408909f216a0b7c15840b59e8e02d41b38f570b2a3d2a1b3cfab09460b743c38c890f4a0d9c4088f6286cf3d847558f9e816b02d4407880b19123db4a6384a305ba3d2c7a78f4d03b611a216ec0f51c6102d67d584a3098901fe220815b08a6016405a807f00e61d743d291d31022444a03fcf671f2a3e647998e7700fe100a039ce5700e50a6e3ea8e62818f01640de40138d821b3c1b38b6c80170a6c2ed829b0bb21c449ca87d501161b5c2a0805d0e3a1a7406384af110e153c70f87f31bf21b0c36889e109ca1a64005801302b649ba005c2c313a608c4208800b258203340778533079a06f40e381150e51002e36886c30d32274c96084411c5611c40a68533183e0e840de800a85374e5436685ad2806170a005c5dd1f2a470c8cb917920160b7401b800a850f0a1c14d8f808bbb3e548bc8289238915063ce8df90faa14cc9d8450da23a3da414490fa818f1c442a480c70a821774906869d0cb60b0c04587d5095a1764202805d0a1a4b043f7450d858625841a18c450606349c28690288fe733f41df47ef8bb2017416184ad0faa1b5c2c68ef1049d1f5634e865b0a4a14bc6fc4793879a23541df4757844e36c2396c9ff152a28ec6c38a228e5306c40a0872f26762c3c5934723998e334c3388cca8beb18f45ac41eb84ea17d43c8408183d6020458e823315851a362288fba84f309e4452465780ba015c1684653865a4eaa322c4eb261918e663986098e5e3232301c01f009117ee153820f1b764e7a2f5c7291de514165e68b97142a186c1e383a1037a47542828649174617ac2fd914b0aa609ec13b8f97173a46aa2fdcbcd078e06f41d08a150c3647542f588bd100a177c8e485af082e2ea409186568bd70b242eb900f09124722282ca15179a2e5c30d83c7074206f48ea86490c960f2c38e8505058628fc2eb91ab22f627e41408f968a0b543c5cb83c7074206f438e8a1527aa2f3430d93d522964754282855384ea45ea282c27b04ee3e5c8d58b9d13f113c61e185ad269e16e467e913689db183c2d185ea89571284241881a81cb039424b446981063eda229c51d1c890fc65018a2487a71cf451e437992a60bdc4a34341a40e33ac23b869708f10bd62248f9e857b289c3988a4c855300648924245a3023e8414491e4845f435c42a412d90060fec35240bb8db63c0a05ac0611f2d01de25591d280b302d406180590e26022c1f4800e80b301dc05a87a700b202ec2988c97025a540c81e8eb90357524445188e71262234445681ab07a6325205dd3b1045e1bec05a80771c822ab418a86db018a02ec00b8059070614ac7f29087061201f412295030d19091600b88dd10f239bc477422f816a03140618077192e0c5405d838325260de40ffc6f7276104b644e88dd072e247203bc0b500ee14c409641ab99ba249a096c88d1665049e31c8600816b3aa40ff8383024e02d4096836918aa18c40d587131d220aa4a2241ab824e1bec09685ab03fe0c5436d80b527aa315402e82451d4a0e0c72683ef1f92388430b9097007e06aa096c05903fe049c05a9435068102d61c181270df602d415e8e8c816b3a3429880b4824f07fc72081ff05ea08bc093824d08d204b21a5ca87151a16a43ea412d870607fc17a8369024e04b45638453069604f41f8840f8e561cdc28243f1958e175c207434b83fe0e0c17a834b025a114c09383f106d22b1c205930c87e30bd40ff8127048a175c1c18369069608bc1f8827106861b6c81c866902420c541c1816302a6057c7478377258238d4961858f12bd04b617a812d045e07fc093824d08d30d2c090852f17a235b2229c22f026207fa096c38303fe0bd41a5822f024e0914126836902422ee445a8423025a192a1d5c2ed276104b658c91732761049e1f8852f045e0e0c0ff82f506d2049ca69834b0eea02844c4871d022a3ce4096812117a6368c32585df0c8a3a6c9208411080e154c3b78353075651649ee860927e90eae4d3894907563fea1a9cc3518ae) (q (ReplayFast.packedGroup 6 0x1a946d5914501da026c04c8591017223640a98180817316441a783610a5e05940a580b912b2099401a80f71e8240dc3f890268133163493681650131024e2ad8053093a11342ad87110c4a11e403a877b031a119c2358cdf1c1e0d7c3bc80691376014c24a849d02f6401c067831d1c561a4c32486fb065618143508b9d24a64ec4a628059069e12042c888f1029606041b094c712b200d40498fc5218240b4608907e8127516c0498fe91fba3f4417290e0830343d48668fdf208e07540da417b863a1c4432186f7197e18dc2de801b0a5621e2034c0530266156c23c818d0e22189466f846b1c1e01d43bd8495074614dc240849d00d2436c1df87f3064a00d4214805b00a205ec6d58cc10296033c05c826501ee410c0c08f4084cb432c7ad818188920a2449d40f781ee060497b876501263f747e88f2f05121ee205cd05121f243447f38e2f01722a6a0bdc1cb0c0e05ec13280c7074209dc8668fdf034e411a132c637258e4ac20bdc69b02f603c4132427792ba273c4e1897129b22502034c6a100ea01a442f830280d31a742ad8053093a1a845ce81330e2211e40c6862519be11ac70780750ef612541df87f3064a016c03480ef0eaa33ba034c69d0ab612743508b9d04ca01a41c192b102dd01a63aa8355219a451c89d915121263dd407c80dd094a01a2132c14d0a3239ec04cc14b0f55014e099855b0e2211e40c6862519be11ac707809900a6436c1df832516b502660c6855b0e2211e43128cdf08d6383c3bc846700ea1dec24a831d1376401c56c809901d226a437d8ea50d4a17b4350405380ea11e43bd89db031a04cc2ad87110c4a337c24a805301d234ac1328cc080a701d423c877b13b60634099855b0e22189466f846b1c1e125435290db0fe602640298265a56205ee3aa816e8267156c23c818d0e22189466f846b1c1e1de41af846700ea1dec24a83a30b0207ec0fc81ef258226ec1df81cb0d8a1b3c19187910d4a1a843488637018e0e842a0813313b62afa099d17b026609943a590cd228e44ec8a0817b1fbd099615682651ef62afa099d10f21ea440c84491091faa0d5c13b8132831b01d423c877b031a12562ad916c85f71d2c132c1510402020210fc3830e1a031a0c6c55b093201d423c877b1e4203a435086a50f0e17cc0c6854d259a298a0c6c55b0932125402b807508f21dec79080e90d421a943c385f3031a06542f885e3019e1c4434985470cc21c7c74c8ed91d6a09dc10f82d704ca4ce43e582fb1d8d198638d83b310e111e62ad846f11ee30642dd86630cc21ca40c986cd117e153404c84788f0f126456c8f208ef7063c9dd87798e361d9a312c6db25d913862a08737010101d62ad83c30e221c7c90687cd0c4a003435e83c300ea0b3ca38809f09c11db61b883e48ecf1af491d46258ab61704312855b0e220f0ca00854c8c4b18943e68cde86370c6c6228dd48d6f016461e465f80b21cbc5c84309819603040628cc106110bd617a91e08a97152c3be417382e6197a33ccb0904c227f20d5d503192e06aa33bc117136d196e3978a0e8ca32f641c58c988c3f0f0433544ab88b247c20b0c161208e416c1468f4489373bec52b8261174511fe06181f50cb600ca055c8970e9202aa1eec3cb2791068e07b81a30f1a0f72213c6a50ee2176a1fad4e907ea12aa09ccc450271034671b80d112f50cee19d8944852f0c3c851935484b318f44018045096248248a24253852e09ba092c1251b19083631f8010839f138c9bd8032839b0e144f7418d9a6e4b34271417981fe1b5c635922681ff1b1c07f85d9084e05e4839857882f31c5c2bc826b059d047e00781792516287c02c876081ff1b1c38b87110e1e1c4c159811f05a2177c1658779173a2dd400781790e8e1db435b847f031a3bfc07f822109423c6433b865105c2018c6c8411f8e2a175c24e809f023d063612c8678823f2b742bc40a58dae0f2c052811f1c7a073408189a3241e24a41298d1f019632ea08fc56907961b5c9e480a50ad20f2c106934b1e7a3c547728423023e073c4168243016a062c0c684af2446485c40190fe823f3cf421185691dca047c413849b0c7a43fa24dcf3d084615a4772811f016a187a0c6c767093606323a9c24917a6226402d85e08e53065463346958b9a1a063f68c4282cf036442d403d984e2c44614803d13010576762815d02ce0d32335c317226d00f608b803c897f3a548ec84bf2025197e2a487bc8cb71b3436781128c2b1c2c85d44f389e610ea300c4cf0c2912ee89384491ed50d4685883510975170e29b85848a9f29c454f4541950a150453d8b01153d150653f8a7b15d511e64559227247111a600e85790e2641cc03e80c1251a32ea1c9c02b05b6137a1c4c05907120e4ca7a438980b22dec1c48c34804b16b4012866b11d21e243f444538b5618cc379928b0c01100e12480a086cf245403e4365995a30aa16ed27d05b60f0489b42b18c7e5152152c24b1c510a6e005863d03ff18fc65541e3986a32cc6698b2d13362fcc0ba8d86837341bc6a7816b037106f66368c99186a318c2bb885283730fcc8b5419b82b20dda03fc07f03c6002c31e83a10336002c03f85d70c7a18fc00881bd039606e40aa8e4b00e6470499282048373066c0e5870f001618f431f80110c621b5c05f80c108ee00bc9f2950d19d6) (ReplayFast.packedGroup 6 0x1c79080c719be1d841e6920c800f03e49ea94c7009e1b5c10b81c1018e0fa4303936302e6072c0e4834f06160ddc412886b0bbe4d3c035827111c62054208849915ce1a448e0821d03ba127c00389250521001e75b816101ea25343bf8c89262e4b4c0bc8007082a038c86e41799f124644146913a82e7031c33482791d6e0584035827501ea2b9c348834f03ba127c4a6923723563e5c724919881f34f5436b83ad10e6455407c8217018e09c41f486690ec245ec1bb920d04c2141207cc30310e60eb49ea827104ed017e07b856d009e1b5c2c78e35095a085c0bc8e610b522bec02f8d011aa630942678a1c80bf16a433893b900be4f7207bc6e70dda34e2067c5af0bbd02ae80790e5034e418a02ac7272299013ea81804f0866033c929804f80aa013c36b856127922cac02a80ab0606033e02785ad282e0702055c04f0ac212642378de5244220fc02a8301009e108c21885ad1b5a1b5c2b093c92a061c3c28b80f700220c6c67e83cc80ab146402786a100aa02ac2b0849908de0b3422b85ad0bbe108c21884111b721a9431e820d1bca3c443af856d0dae4f24a81883f0b1e2de447d81f50fe60f34050897d019e26bc35189a6819f237c19f827916e20164059d113201e069487240ab809e16b402a85df091e198a039c0530799015602786a50c7a08346f286d70ac24f242d695030e1e175c924922115060b2402a80a708da20fc07b8ef10636093a027c5ad00e602ac0c0804f00aa00743af950303d608ec07888bf03fa267a055c1811e2216b40398293075a006c13885df00a206f2039c1811bd23c4428c85ad0e1e1b5c0bd863d01f202ac03e80eb1572149405987fd00e6033c41f816d02c60564063926702e6177c9209243080e44ba0b9d28710ea418c1bb81730c2223848e040cfa97a167a059c0f9030237a40bd85250c7a2ae436b870f015602cc1d685d7081d02ce0c0817b01f216b40b685250c7a2ae405980cf1f7e031c33490630a9e046c17891aa816703e40dc816d016506e60c08de901f205ec03e863d157216b436b870f01561d7c43a93f501d606e4017812108ee237c2ab81730b3d06e607580bf032e058c46f40f982f6060431e8de9195605ec31e818101f2157c0dc8f1110e609c41d681bd908a19a20dcc18101f21a840bd863d1bd214642af859d0b32155c2b1871d0b5a1d7ca8185d71a9e45ac071820910ca03c445f8263037a39bc19b83990372435c1f341bd8a8a06f2131d27d133d082612481811e2216b4943875f0bae3c946a7863d0e1e1b5c2c880c7264a05941d0815b069e3b2c3398f4701ea4aec0dc836306b60d0443a40f982f618f40c08f110dae1a4c2c882630b36083413285d7250e353c792916b01c60b5c07c82b30492085c063887524ce4c940b9815b0372359c104878f05f903e60c08f110bae353c9438f2501c645ac31e820d0d42540c2c8886501e223ec45f906f03ea07e41f98ecb11060d5c95d80f91ebd09de13c866884cb16b42ef81811bd21494439924321a9098ea81836f0477060435041eb8302540c219418d9f56129c7d441819e3e05ee3ea88748297155c099c57d0b3d03de2cf85070a11033e00c802f13b24902064ca971f2902e66f18d00816f4fd49d58809261902068e290e9222a466c8d780c9202501d650a8a3b07aa2a52034d10d055d014e03a855b0e221894029808104a2276436b920d16e601a42e08cdf047615346a483b30d86175c34c92df0f0d024e32d8a1680d3156c388805300ea18940408251241a01a46a485d70d4a48fc24c40698126156c388805300ea18940408251241a1b5c5b9927d0116119c707835f016e174c318863d01720c7470b902900d102e606381cb147e303c1d091550cce09848bd40b784a223543c9878b228a026e36b8592812701d402980810e22156c312825116e649f4049809b1c1e337a04dc07500a60204388855b0c4a0944049920d16e608ec2bf858106be026446a91450f2639341f540998bae18c424e805522e1024e79585d7150502062ad8711031e0f143b3871e80d3401c4dd405380a62dcc2ad80530e2241c49ea862500ea01a40408cdf0f0d02069ea8549010101a62ad805300d241c438886250476026404993d50ab6072c11d809b0742031c6dc85df016e4b642a940b7882228544a089ff214a297a04cc05300d2156c38886250476026404dc0931b1902662ad87110c4a08ec03480c707423e5c029806916de4f5404985db06b2177a049d0db21bd01a62ad805320e24f5403a878700a6024c2188e1b0ab63b94034831d00b20d3c38886d716de4f5431280750902119c66f8e0f091e0d7c8a285d106b21b4c3f9928f06c60dcc80386a122f6033c9298f970132531486690f51fbe3874849409984c60b948eb409380a6156c7728711241a4f543128d49093a119c66f8fc115b20332034c55b00a61c449ea862500ea01a4029907127aa01d4040c55b0f0d01a636b80b719be383c1af876d1375014e388855b0c4a11e40c6846b19be383c1af877900a601a418e89bb06e21db4369851b0bde1a72034c77919be0d7c0f582750f2217e434e405380ea014c388855b0c4a02043988aa115022bb41198b5080a704cc2ad871108f206343128cdf08d6383c23380750ef612541d185370902014c0348059063a26ec80380cf0126))))) (q (q (q (ReplayFast.packedGroup 6 0x14946df8531010615e436b86d306b60e8205bc03d0706004c2ec80730a4a14bc05384370056490c9f484111bf2176c6df85310dae003c36980bb00220c3405b403d8026176403985250a5e029c92193e91bf2176c6df85190a62020c00386d7007a003c3698011067605bc077824f018e0acc07c831d01f714c4297801100e6149405385db046237e404185910d4a36bca7e84bf0c5e078a07cc04f029a0b6c4f2869c81df01cc2ec92430ea60c5435292c1029900f600985d900e6149429780a7086e37e42ed8dbf0a3214c404180070dae004408f86d3106a0daa009c5250a5e01cc36385b100262f4c01e856321361d34127403d8a5e149403985ab009e00f43a98098807b14bc3638013010603bc29280730dae1b3c510804f081a14c435294fd003e00f2077c16502a61b1c03986d70d9e14942978013144216ac02780ef13d2072a077c1150a4a01cc2978bd30462146429880830ede03bc00f8389265a3292077c52500e614c429780ef0106007a077cca5165a1d4c057840a8027013c00985e1049616ac04cd0990d49004e298852f002214c42d5807300ba0eb48aa80570b5e14bc292922b009e10340418007002605bc9c888df0165004e039805d075a015c2d7852f0a4a48ac00c85ab1b7e14c402f8007009e1b5c0ad859f0e3a02641d086c722aa103400980b311be07cca5f40b39282273c4d989a11336186c25540a7a4f6176a04cc01d002e006c1268bb91dba176a041c52f00e61b5c04180990bb6178436386cf0d8201442928a208133020c297905e810714bc0278631010605543b893ea810718f403983ad0a5e41cc02f80070b3e149491e871d02c605b41a6808316f217a492180bf297e031c156894112ba2554119914a8107017c003859f0e3a058c0b6834d02b201cc38a86310c7a0eb48aa804f209214bc83986d70bbe1b34360830b292a031c24d917a80bf01cc0279415014e03bc07d80b30c62017c0fd89e5001e16643e486a1018e020c04c91d680bf166428c8fcf01de02cc318814b010603ec8aa8073009e505436b821700be0fa400787c88167146405980f901de01cc02794150dae032c0fd800f228a3c342cb40fb8c7a03bc28c80b300e6013ca0a80f903f6003c07d89e5100503ee31e80730dae4f5462a86f30a5a48246ed824b25be148c1ae8a2081df013c28c85b501f618c4077414b9f9e1a8207dc5190b6a1a9207cc83f198103be35089e51f9d02ce75480c50186163a053c5190cca33a404188030a4a1a74318915507b215b4039804f0e462dac07b8afb249e105c9ee4099a2aa001c906851902ca017c0fa92c1058e237c782408387b201cc0279415075a020c3b8811e810701cc1d686d701060b0c2cb40839c6a4b0490a4073800e37947918561009e1b5c039863d0a5a200c12c86a5073e12c4384869125be529c2698ddb143e0d7407d89d9288a1a62039cab9000e37942b0804f0dae020c9ea807320721c7c36380ff0bbe21f43c3407381062dbc0038de527aa1584027809915b202cc05389db0f0e007421884ad151607f40298073014224541f4818920de5152039c04f000e379404193d50ac202cc3c3809915b212b4053801d00e62a2a059c04f01064f5404c80071bca0b1c94786a08157309468d87f716c1026604193d5000e37947918561009e126423284ad03fa026466180aa8133020c91080071bca013c232814b27aa158424c84ad228a174402981fd08621014707835f1e460262055c6910d4102669ea83e9079a02844b086ff00b20e6405993e08107001c6f28f230ac2013c36b80990e2e020c24c922108ca10141af8e0f095a17542eb805d03fa014c3528cc1228a03ec9418e13079a072c0c483431d664f82041c0990ac2013c16480828133001c6f28561009e1b5c81c871f08ca03fc041d23f01321a92003c04f0dae001c077815f0c7e175c04185612442213438f801101fe0262041c59d010500f601e8bdb1f95020e0af80070c7e3b142eb80ef0106031c0ff816b2649020e003815f01de020c31f8ec503fe15e40af86310d42013c4f280ab07d2001c33f863f1d8a175c906833d264a41bc13f805907e1020e0af80070c7e3b142eb8631009e1a4c2c8869b210a274c04180f92419020e3888b75257e37d43b5845d0e8e19bc39f94150912382417f808301ae0586032820682bf001c36b859d0d4a057c92982c3042e1c7c95e87d5001d057e352859d000e494c07dc2c301fe4832077c63d01f6176440180ef257e003c257944481df18f42ce86a501de001c42e82c3060503ee31e80070d8e1674352885d01f30b0c92940f587ce0d940cf82f4800f14c402782150422001c05080f50706016435b877503120f9c29781690b361464292815f08ba0d2461d86d10d9e2ebc0d586690bbe111c4d8838b06a503d62ce80f5000e0844055816b07d2470207ac0070142167405581890732057c6de40ab8e261892035c5a9089e179a003c007018e1a842cd8211043208540b4859d02d614640ab852502be01ac92993d5009e1b5c10b83e900460ddc07a406b818e1d84906869d0c0e1a849ea804f0dae3c8c035821719860b1c4bb849d258a104405581c90e6e21ac55d88150c8902ae0558f0481eb072c07d406b95223c82003c59b0422086410a804f0b3a333c297816902d614640ab852501f2) (ReplayFast.packedGroup 6 0x105ca2c823315e5021668b935703da3072041c02f0c7a017c158402f8a5e004c039806b0106155c01386d720720214017801d180e39a45e983c1042e49f2042c0130aae01cc03580830a9a15fc027914527aa315402e933081074e54042402780261c4402789290e9a009c0418099002210f40964099815e02640418027009e004c49487110d3a37a45f28e4d07f502be013801300e614bc0354099804e004c2ab80731d9a39d42978dbe8107009c0098557000e013c2cf857f228a020c9ea8e7525161b0c96f408380e6004c49487110e9a013c2ab80070b3e15fca2b81fd0dae1bac1f3805f0d4a451423893d504a608c496f84db0de6241c1d08189018e05c42ee872c80d7135c6df405f80be1c0455c405f8c5e1c04292806b0806017a035c073075a2b1c041863f00d6149420740858026155c0398007009e500c2cf408380e6013c009855700d617643ff80830b5e1b3462a94090a9a15fc8a240838bb216c436086cf0d9a315436b821704e2072c6008c23070101ae0358073075a175402e85d70a4a013c36b80130aae14bc92193e91b7e37e44e48a4f042e093a035c073075a17542eb85250026155c38886250a5e490c6df8df9151d017e3cb8aa88087401c0e540278c7a0832011c6e70ce201aa009c05f00e6013c009849f08f612845584013802618f4318802722aa1494041852f00be01cc003804f00461a6c04c80af010a459c6bc80b11a9e02cc42985891e4a010c0ad816505020b5c1308f5500423d1a059c6310cfe21cc13840b18bae4fa41388844815f001c041801300461a6c04c8073009e523401386310c7a017c349859123723ea48f78043015e02dc8f391870bae0a0416b915d114200ec8634023804e149400986310c7a017c0398007009e1a4c2c8859f0d42008c05980bb01b2035c058804323de3ecc05791e881b3461c06e80af1f66461206bd30301ae175c7d9915d224609ec01d80d91142431a06bc59101ae447c06e80ae81af03640308591015e16448f3904908fa11ec4e9802f019640747b094bf10b6069487640bb816601cc29280130c621a84011808300be001c02786930b223dac7d58faf1f523e0c02190491f66038403282e513a63e9c79b8f61220102ce0398525002618c43508023000e017c91e80830d26164404280b31ed63eac7d78f830086038403282e5040e12142418f371f4e03a464740b3809e01cc009863d004e35e429791670a4a18c4011808300be02cc42991890bae09ec8af40b3802601cc29286310046013c297863d004e459c6bc80bb0a3245542c88043016502ee8c6827b088a458c2eb91ec816718f46bc916700de02cc33a867b1b1102ce03088f5010a1a4c9a387430f461e7c05985770cfa116466d40b780c246846e792d700e24a1c8ae40b39a9619c42bd409981323dac06f8f908133036c06c910a8087001c36b81db03c2079c0f290c9223242340848d1f0dd64e42013c099008601840098073075a175c02f80070d26164491e80b3004e2cdc35080dd0cfe02dc8f391b5230a447c042828105ae076c6e69299203a0acc56340b781ba2cdc057d4e9088a25e2013c0990086004c03983ad0bae18c42c8869b250e009c981918707ea4612013c693000e004c03983ad0bae010c04c869b13a63cb4013859100be02cc0ed80ae816747a41fa91ee804f0974891911f220a009c89440af8132004c34d904d000e010c03983ad13a63cb451680610bae1a4c2c887f9101602bc12e84c4815f010c0308591013201cc1d689d3145a004c34d904d000e3cb43fc87990e6e046204cc04300c2004c03983ad0bae1494318808300be001c0278591291a11f423d859f247a274c943802f0182032c24f8f61060652fc1248ebb19be237c1f4829b20de097472d82e303b2059a021c01300e60eb42eb86310106017c003804f1ed63eac7d381db0132523423d869b13a64a1c0608faf1f163cdc7c1830305c2010c2448065056621fa04cc00701063dac02f8fab03b6004c03983ad0bae3e9c31886930b223ea40c6808501321a6c4e992871f5e3e2c79b8ed11f06035c17081608133017c041818d1f52004c03983ad0bae3e9c7d580071ed61a4c2c88f9101be1a84241867f09863e0c405806505ae171201ec11d0d3d004e2978073000e013c298852500261afc36286c10bb61764053924301320594059875307320cf43a681cb0d4a08bc05792c107d2067401e40b38a5e004c35f852500e61b042ec8099070610443628dbf0a3214c41d08e4d01664ee431781c910d620546e840b38dae004c35f86c10bb6149429780730bb24fa4053824f0e92026429883a10d8a36fc7268383082208c46fc804f22aa4eac0598af326190266298852f002602dc00886bf0d8a01cc2928dbf1c9a016436085db0bb2490c0418007009e1b5c34e89e50332026415984d5128a05bc43b92cb01f502662978013016e149403986bf0d8a36fc726804f013102de29280730a62013c28c852f00261b042ed85d92486029c21b81cb27d21b14041800704a602dc00880bb0ea60b741a9866907ce062428683fd0bb902ee127894502de4e440a684ff259202fc9f08189191e3aca05bc519002614c437f403da02e4fd2009c0130bb201cc292852f014e10dc015924327d2176c01e80b701de4abc05d40ef8a5e004c01e80b700e6)) (q (ReplayFast.packedGroup 6 0x32849b040ef81f203bc32180c681df01cc07780b7071e0e2c1c18b1d164a2c445da851f163e2c5c7058847102a4d842958b1481f30e0c07c8bb5018d03e607c8533018d03e602c827500e603bc05b838b163a2c7c58886271ba502de05b80bb800e4ec205bc00700e60e2c02c8383176a18f413a853301761cbc05b8c72817730dc6eb8c8c80e702ec35b839700e601648048b7a817714cc039805901762e62039c0f900e61cac35b40738a6201ca07cc07300b203e4298865080e701640778073161a01cc1488287088201641c18bd717222ed45e7861b051618f43a784d504ea1b041428aaa8517016414880730a562eac1c1828717ae2ed45e78bc90a3e106c1458bb280e70a44143844100b20e0c039852b0e5e2f046858b85176a2efc30d86e705362ef428f841b051e2eb214dc383176a016431e874f09aa09d43608aa7050b17648c582f1050a46ec1358fac80e703bc977807285231adc39580f90d6d0a1e02c8739255103be0778287070e0e4432f4287865214c4041427f8e5e2f2213bc05904ee2e0c1c88b030e6209fa13bc38f071603f6636853103d61cbc07e41eb98de24246a981eb04ee32d213fcc6f1212354c13f86f703d632d41cd8b67288d09fe5368bbb04fe24246a981eb196a0e7c8438d4704c2154a13fc38b18dd07ae9db81eb0de614ac68382871fca18dc055874f1a8609fc63742879aa214c414841eb9a8e0a1c6a1851f1a4214ac3768a6d03d6341a14bc2871a8629b411a8d470c36147c2958d2118a6341a143cd4714da0a1c6a8863d270a09d46eb8bba85231ce46a042878e7631ba13bc52d04ed06061e3839f030109fe5a093b914da14cc65a841b04fe2eec7f2851f1a8e296c690427f94da189c11b8af7285e1f5c6a687b101323bdc6a342778e7a3502132c2bb16ca0ae48a0426394ea27fa12ecd5514de09845de420fa6ba0eb200cd2c5033200641074259a86624fa12ac15506cd094e097824da5f2455211dcc9f1966332c3008cb8845f08bc39b823a847f301c427423b845e1cac4754233800e4d92117c22f11ca1cc4497422f8a6208ba0a6c18b029908be9e388db0e62245a10ec5ad0bb221d43c4800b11723ed41f641db878208748aa839b1a762904530822e83ab07540ed90e6845f08746789154843b1cdc3048c7320ae14c48aa4219827a016438286ab0d4e3bf210ac255059508466b082611781083e6f389990775083651d8941040229da105c005010e02241d390031151082637686f11425081e33c8b5283ff08dc20e83310fae1f643d8869483fb09841c3917a83eb34cc5e78d151512132c1c3870283db272c08b8d1480bf017c4dc41eb88360a3a0f0cb07022e25b20efc73118c107662ca90ae83930f1c1248344838309845cf41bd85ee0bc457141b980b20f9a0d5c3cb0921069e6b78d5e833b39b4305418d8b462bdc11b860f1df906066ab917a82f7045c0bbc237066a05dc34087d882f308dc97041738e1236ba09cc13921e503461c28296806f00dc068416796e2094a0b0c68d1d79057e20384f281bf1b0406f414d864208fa099c5ab07fd047e02c838c801301640044119820a0cea07dc5b70fc103de37080f681f3016485b40ef80b24f7a074c6d109e9037e35c89e881b31c4c2d586d7167a029c37c84df063a0e4a06bc70f0e2211a459f40d58bba0a1c7d18285230502ee3988b7a81672e545cc8c2f000e4272012c0830a66376c01240b181ae2e12012c0b3004a4d9405883a10a3e02ec06c8d0b01aa1bb43778bac81ab4d1406a851f2416037c1f380ef01d2299430d91e081df16843568d8d0bb2082c11884110fbe4a4470187d9260a2992074c4cb283e51dc20887d11fb2178206fd34501aa283c30d83e723c1036601280b10a560e8206bc7311789035628f8b9314860d9465b86ef1c061f7c10584cb154502ee01280bb0bc2176412585af079e38a40a040bba6ca009405883a1079e147c0a080bb1b1a1b3ca3840bb82820f0c20883cf0462092ca388de7061a10946858af3017637b440e40bb8282080c92289c51b8226aa05bcdd7185902c659e827322f64ecc057870d0d8a1b046c685d9016200f48e09471028100f61f393bf07861a44738803c81632cf405883e702824702059cb7d1ac902c62d695030cc6118c2789504804b4d9431e863116960e84012880504e645ec05794f10e6e436451840af9ac62f0a012c6310c7a181c20885d10bae09d48bd80af004a2f0c1309154804b072c01183ad004a342c05293450fee52a2057ca77015e0eb405294a8815f29dc01180ad8d52342a055c45327a9026631b9024810b10847dd408380e60164507942513e901ce02c8b1b170a0e4458240478472169418882a72522497c5a687d70fa2011c15187c72652364c10786550cb2219c06a81a7090e0b9c25481df2621017e08b8d0a809f0e7ca09402f9f1a1c2c7c94027920217f2011cdb90759004e2b08216800f004c2ab800702661494017863d00e6009c02f804f0026181c318915527ea155c3888083010a404431280ad27ba02640118e0c81332bfc21f8af0804716a407b86710046179c4a48847102a4ffc57d4085805e18f4318805f22aa020c0398027009e004c36b860727ea155c0638099042e4f7407b8085261a105c57d93ff103231fc0554099818e19a49ee930d2756) (q (ReplayFast.packedGroup 6 0x7b40fa401581aa104431e8085006e001c36b801507e21dcc1e28dc1134644dc56d830d0a3e04cc04987e50dde3c742d48a72802b035402e93190c7a021401b8275000e06842df8015040a370465194c1049e0acc059851f028609845fa8ff1100e3e1200ac51f0c7a021430d845b00e603542ea80070dae04c484d871f034a1a7471a92c1078a00b411383fb02e6163483c821d002904c630d807301aa175431e8085006e09d400381a10ace15a42ae88b90b0a36bc1ed8b3703ce056c0b594c70976462c17185950261035631e8085006e17842ec86c70d9e16c40d2871d076e007c10240378c7a00dc17a82bc80ff24148f040378c7a09d4003851f006e15742c2824505ea2fd201bc63d08ba09d406a851f073e001c0d086d721361c7c9ad8e35258204b41e282f5034616342d68663043a01fc5fa8481006e3e820d2c63d0dae426c38f869d07920fec149824e8347406c7f582891e69066e1e1871310ba001c2b5418fa4c6190c0194161a65614c46854093800e024a0a7c00711d904ce0038d0a810b1dc413585e080471cac5ff4001829e0ca42d58023000210f40c74001829e0164086886b0fa616ac01182312522021436b86fb04861eec000871524c21b4a042c10d10d620a4a81842f118a233481888c11dae15dc46940018b56008c12180010462053c086886b0fa61eec09990cf010a18c462a8c0709f206fc05a408580b2043443587d302c100062b38701010a066c00885ab0046090c0a78059021a21ac3e98231252221bc5db813d119e1eec099800103460ba439982a11471068e968907308b6175c17741338b561b5c37d805911f204cc369419b829e0ca421e85ab0046063e02c810d10d61f4c1188161a5220f42099c6d1061a43ac27d40858a52021439b85ab041e08c40a78329021a21ac3e9805902661c4c18e8e4d24fa2764273819b2476063c0b083348337053c2d5820f0e6e04cc1e2810d10d61f4c1188059066a0ca40b0c72b156904ce02c810d10d61f4c11892910e6a4d1400383d0810b053c02c810d10d61f4c2d5820f04624a4431a88150856176420880851246231492288c2810b18d409e86fb02c2116c2d585d908220214099842b0e6e043443586d7102a384c26484eb15a5053e0a78033073200120a7d2a10273001c742413384964d3c1d6413181c203a2086c13d00b21c1439b872b0e023a349d88007190a090408693ab27e20862086c5150065041e36b89d481f7490c9f48326808f08bc0234021845e0082074c22f10b5028611782d8800708bc0014081845e4a62034c4b10f1500162d586350bb218d44889393084201a4002842d1aea1bec36b85ab01f63a9478380591d7a11443b090912796185c43a8081049e425c96183e91bd23fd2040c6fb00d23af402c84510ec2001431a8421085a35d472680fb212204441de842100d200142168d750df61b5c2d5863501f63af402c84510ec23934848810d0c2e4f2c95e933c80d318d402c91d4806701a401980498a620122034c03328aa00cc5ed403984921782019c39900b200cc9928255007200fc0b190972506066a01ccdbd02c600cc02c9324806700cc074803302a601641cc803300d205643b0805d1c821b6ca0e909728923be4600822909d214ac0ab815f1a7a21dc32482eb1f36419c88a83a721d200e40d14069806605641cc8369010200cc18a80590ec21b6c20483750dee101405081071e5221d4034813d23a901a68aa866900d20fec479410781d200ca040c03300b20e641b4814701020f0409880e982a61a2a050c39906d2051c18a86db00b21bec726840901020f0490481310d1602840748107177104c62eb8131188902061cc8369062a01641a3813720ba053c2eb8089010e001464b9491010104c664b9491041500ce09881332506095402c839900661bec37b86fd027236ba099c0330df61bdc37e8133027319243258f29000e3ce419c413387320ddc01986fb0dee1b0402c813304d6475401f86a5154904c601986fb073204c409c827106ed04e601986f70df60e643ba8f2903b601641b880690266095413586a5074904ce1cc80591b5d04c6018813880670e6418a86db21060df464b80330e260f043ba8409044a372a019d08307320c541be8c971c821b6c02c928325e24af412a816f0ec204c402d8b470242102421b8133188a0da401988b50da603a49618307048e36343ac90d323ae4394889900f034a09944a88aef12ad091e05d864a827300b400d87a707820e647208781212e04e421d42139ffe19a20ffc0c1259e32ea09ac41d046e01cc0ff86af0d6217349cc8a52823f12c49d040b7910e04bc1ed407380e60e2c1c7811f016e3f5a08fc0b719e103e605f8e2d0bee39ac109409b89ba026a077c3c7048e3a9a05bc0b70a5e0a1a05bc28504ae02dc039838f07160a146418c350c4e03bc36d8c57026a0a2c08f84cb01f21c449d68697240e324442c8c4681f30a1408f80b700e60e3c1c58c830836189c13b8e67040603e44da881322aa324492a8c0908ae2732145c519050f0a149d841358c4e01cc1c7838b19320f241e383c1132a2b245f782352886314c41c8c6327624ca455e817102ea04d413b4285816e14c49ba83830a622ed4039838b0c72147c298807307164d9c03985310a560e2c9b680730a6214cc02480f99c16) (ReplayFast.packedGroup 6 0x124c246887507ce14cc00f80110e1205cc10291c08023176c40181670a66001c386810702d6114c13489e50032304c008403787ee14cc015885d07ce03fc06b402b837e176c12486d7042e010c00085650ab208fa00ac0150f0a010a00ac1bf270a14cc05581bf084e0f9c2ed86a5002a06cc01b4025837e001c01e8043004a176c124802a804b06fc2d685ab00de009481e83c70492049401c80af206500960df86c10e1a001c01e8043004901be01e8043037e1b0438686c7000e01bc012c39d004901be0df83c700721f242499032808706fc36b821700861b042d6870d073e0002021c1bf0bb6176412480012a06068c2468662807b06fc1b68c07007a1c4c1e180010f3a229c2d6884e807b06fc1b6800700570fdc012401f800e003e03982690105001600081bf167a1b5c002802b0186032c0fd801f0b064e5c007851f018e00f40e58189074209bc8bd91c5008616ac05384de808727948aa85e5238d00f636b829500ea1e6a00fc1bf167a00ac06580c3002e001400385850e2202ec42e801f0496451436b85ab0de63a92015c1bf000e00ac2c684b10d3900ae00281bf000e00ac2d58d350b161c4404d402b837e00040028b3d01761bd438682710a1623fc1f48380803f07e405f8b3d0bb6178416885af0cae3ec40e2847e802f06fc0038ea9002e4f548a280cb061224b200bc1bf1e11001600281bf0d9e3c242ed401185ea3acc4b2895b04c245fa002c1bf0d9e029c2ec86d1000e0014044802b0116030c062803d0b16144c69b851d086d0016008806f000e161481481bf0d9e176c2ec86c50d96000400280170446007c49e8756803f001c0b784f9020e1fd429a40178d9e3a84082810b07290016002853321860e82002c1bf0d9e176436580010dae00141ce852b24b203ea002c1bf0d9e029c00383a11aea301c29a40018dae001c0df8b3d07860004002801f002e01ec36783251d42010a03dc3c3037e2cf400387b30962200413840178dae001c0df8b3d0786001400b40758b5609c200bcb3d01b209c2002c017005624ac002803c80df07bc00390290b0a00f408f821b1006069201ec0c3018a163200fc007037e0f0c0008011007a4514062801e807b244c2ff84b10f65007e0008007002240a40df914501963302008c0071d4500060df8b3d0dae004418e80010e26248c14a86cd1b8900460df8b3d04de072c00081bf167a004428e85db0bc21b3436085af003e021428784130a3e056c063817d00ea470200fc3c305a6015c287841306fd004600081cb04960f0c0df8b3d000e1b5c89b86d10d8a1b3c2ec803d000a1084287815b2256055c00880c722f6007c8894005a26e1b3c36280051bed00f61e181bf0dba0364002c8bb1bcd00060df8001000a010c01e92df0d8a1bcc37d80c7074245ec0e583c31ce217fc342811d23aa19a414191aa807b00040028043037e176420885db0462029c66f83c3167a001c2df82b3016a00f49b58103180e067429a84270d4a0edc1dd93190d8a3914386821f02ca05ac0808093002a066c09187251986127c8c5826104be02cc30a807b00de3d2479d8c1b1edd01be7c3806f004241da049d319000e024c57a80370ae21f3c03d4101800e337c08088c701262bd42b8918905123eaa080d319000e14d411885bf002a048c30d80b304c243f48298f8302023fb2081c3c3037e029c6f3403d816a06fc0028001014e4efc348810307d6030c67e803c8207001c60388030a6902d600281bf000217640038a47016a301c2038cbf0a6902d61f1831d124606fc05385db07861c4c00386d7016a0ef40c581110212040c6c7811306024b1c22182ce808706fc59e8271037e2cf413781bf0bb617643898b3d000e1b5c491831d0df6393447c83ef02220efc50f8bb50a6900160df8001014e17642ed83c3167a10840218de704e24a2c50f80048087000402180bb0de6049a021c1bf0002176421080a70786010c6648ea119fa062c91d4043837e00042ec8421290236b40538cdf07862cf40038133029a4efc1f580c30e4a33f40cd8042829b0004a408dad037e029c66f8b3d12463a840a6819b017505360ca903e826706fc2ec8421054a176a000c6cf000251c2097c16b025d017602e8b56825f09f413440018dae085c09993bf01820f0c3678e710b5e1b3466f81bf270a04bc000855b0aaa065405a82d1191e1782097c3c30d9e39c43668011029a3a82000c6d7042e04cc9df83c30d9e39c40df8007000214a42b581db16dd000636087130dae16ac366813307ca06fc9df9385042e030466f80070a6a159450d84f70bc200040ef812f0e6e04f471991fd18e9077e395824c83b716ac2d786c1250e175422a814f82da09b2021c6911ce202fc1f1804304e6094a099c5ab037e4512091c13304662bcc0a7411382aa397a05bc0531c4a337a00fc01f041902be56c8c8e803f45540578261171e08044b840018a52055411880070a26161402c86a5003e0224a8189230b0e000405b81e2803f0b0c2898c070a520554121824b0cca001c36b84d91aea02d409181470226433c38f84f712ce176400f8a1b0b420d94395823a837f001c97241a58e222cbc40b8986834716b4a8288751d1237e20a1c1df1a65024e118809302c22c7c6308b890666263a049c007012504c631e83090be9024e9b2873100bb)))) (q (q (ReplayFast.packedGroup 6 0x8c39a85252689008e14e810d10d6205480480370082456401140538e02014c7464121a2b2260a029c70104ae402401b829d021a21ac40a81130e024ecc0c8804122b24c3201ed0ef02260a7401e882f1e46246201ec29d027a0434435883b022643bc1e3813704623b7c0298069283a045401e810d10d620547bc804124b63462029c11321de0a740298c5b0b7220ba029d0ef00d2107c2148113078e1c3c74280b3053a048c029855b08de16ec77681cf0b660482091c29d0822043443588150082080c877806902261c0401e83c70e1e02cc68441218e1e314427194a11b661e2460092670d82035c1c0411f8a9a010208ec6e315a9044e08e8619022643ba08ec113053a043443587d3107604f402c87010b921abc3294113853a0434435883b027a044c39b872b1596324c7708a3c822701a414e810d10d620ec39b8e8512361cac35d4111869e0f5c5fd410ba9e62572084c417006d04162b1808082073ac4a024101a5e6010207fc013276103f68e691cb0a72438a07dc239066903d68df91b107f2445a071d3670a62038a073d291046220b2071cec118c501a601980688007000c91a40dd8006085206dc00307b903660018f5881af000c1f240d580062ba2068c0032071030e00189e6816b000c60640b38006481a057c003279102b6001832a8157000c90740a78006389a050c0030dd5026e0018a20812b000c9e5409380061e42048c0030811022e001871e810b000c369403d8a4e00f2040c003042d01fe380936f015a4b8a03dc55b008101a6395806900163a02034c29d20b1019e03991d505123e5a031c57323850186309803680ab000c4d14049897200da020c041121203f2022c26101a1010e20d803680831cc40f540138006004a006c00307821c4c00390390e9a28ba001c00302da0114774400380864ddc00686a100060124020852f00d10106030804926ee0034020856d0d6a1af436a86db125a07e4063838107420152030c52f0005010e28e800280834ddc006871b0d4a1a8433f82cb00ce3a62001cdb5006e000c22286d70db210d47804003806e4cd40068ed901b61b6436b871913d601249bb86d50d4a1a84030853509fa142c71c804109323c2c02b84a1087600c4a5b8eb5050202440018ef503ae23ec0738e7c80831b6436a853509fa4ddc00686a11db2012436b8405028a010c7d2904f1bc205ac7088e991cfa03c40204061a6ee00343508ed90db21b5c38c89eb0092166c73e80611e1610140a28fa5209e03c46f08e111d32010647d81a9051a0102030c0490b3639f42c89377001a1a8476c80db0dae1b64154871913d61204030869308ae12849128b21101e20344058401191201e4050845f08c23bd429b864f11f607ec0a586df033213f42858e59027e38e2024c04904ce13f40ad80428093018c71c807f26ee0034352807b08821a4c36a86db089a056c0ab80c71dce3bbc739804929d101fe0318d950daa1b6c0ad80c71b5101ee03187190daa1b6429a859f02ae38e2031c00d26ee1a9435086db0dae01fc12882b30cfe3c3c03181e526ee1a4c0068ed91b6a3ad403d84a305ae0a04040407f801a1b5c38d86d50db60b2c2708e9880f7003406e80e31b4901d60f08ba680df1cc40b0406b9a1a045c4e040678dae1b5436d84e08083003476c8ef51cfa01046f0400d80de01ac03380370dae1b5404a800d0c5e42e2037c06f00ce1b5c36a94f71e2501be03386d70daa01bc32482eb1e2501be03386d7270e1b54326800d0e421b5c36d825100de1b5403a406f80d6019c01b8b430dae1b5436c86db266a112421a8f130902193429a8693001a1a6c2c882511e2e3a6403784a500760b52035c6d70db60acc12882b300d601ba03ac4e11b3901be9ad8de080d73a6415c8ec680cf14bca7240558d7a1c6c36a8ee31dde0ee49d9818880931d743d28810808b1b5436d80c680872cec774403d8a424ec201cc16302d241cc1564037809232aa015c05522a100460df8010804b05b48ea4017857609940339000802b2a5411a8d7c80232cf412488990632176a005c0072762001631e93850a6618f40058045000a376c096400b8c7a4e1400880051c6a18f405591450c7a004400292c107d600540058874802b0044002863d0a3e02ac299808504ea4b041f58007002a0bd415e824516e62fd200ac63d1cda259c2088011000a16b46cf852b0a3e02ac299808525820faca488007002a0e7c6228121212e1e2400b8204802b259c2088d9f0a3e41b44ec8b7310f600540cf401f87a629e200cc07f23c5005e07a82f5002b08140d881b3028206bc1ed890d0ade0a5a008c63d0d49001600280110b5a06fc021836d0001001600885ad037e1b043868533073e00143528085002a2cf42d58271025e009200ac533002200542d681bf0d4a175440185ab13ca0fa41fb80d4802b00442ea86c70b5a1b5c36786c1002a200ca1481bf0d4a0b1424b82c3241a001c295856a802b06fc00886c7000e1b5c494801524b21a9400b85d50a66021430140178bc2195c6874015802216b4366871d002e153400885ab0b5a20c44014011837e176c78483f700221c4436b92590a56005401581bf0bb214cc0358df92486376c40186a50262155443a89e5032d00462958015005606fc2ed82490bb2009400383f70a66109c01b87150ad6) (q (ReplayFast.packedGroup 6 0x3aa409b93b1001a132c11a808f083a04ac07f8e0d01ee05142d1860f1bdd03fe153825881ef302448d8457091603da05ec73101730284109927f254602e4047932102460bc439e811d000e331400a813d0e8250c43e086ad1b850286109945d079203fc05080b9024649fc990812105e202ec662801514fa02f470640a181764c34662945d01420412085c34f1d5a04ac09281650f42040e0a290c51c1902861e480ff069e3ab409c87310262028453e812b083a38341898102820b1cc47208e9681ff1c4c90680b4815301cc10940a782fe02ba051c7130ec2052c085805907e2117204bd21702dd01a68e990e50a72474200ec1430aee4182009d1c9002307147cb400180024ec40bf808080033a340098ca3003a05c40008cc5002238340828069012e03fc754812f261a04c45299257240901a61e1871300d1025e08d873103c100767468013111d00467468013112a000408283c30e2604cc52388811f9a51c41dd86830da21b141928097003a00440f481f10326028c2dc80a7253d028e305862a80233f343418895117e330c008897e803b1a0c1e187130596028c45b8301011600740c840979d1a004c5239471020a0f0c3898097014645da04bc11900d337ac9d8401d815200743154011a8e20c941e183bb110202fc04b94b5032a33f2000c001025a4eac0088e8c80030ca47468001289601a20f0c10d2641077e0ef93b081e30c1407840f782c2042427540c3a8ba051406181e103ca078c109841d099a168c38e860f0ec6171c41c93f51d5204dc08a925502ea03dc29e889f0aee0c3418983470732044a0f2d3b10ac204c20f1d3b10abe4c320f0c17f276102d605a93b0825b1e9c09640b5816a3312082c1052761077e0038cc483b7010c605410d821a045c95141cf8e62038a0e5c1cb016e06fc50841cb942606e45e341a980c2284c0d48bca80c301840df8a38806f112c01b41c5888a00da0dfc61b006d06e63138036835b12f401b41a98c5a00da0d2c53709cd068e29b92c4833b14dc93b40418aa201020cdc5550081066623780408327064c020419588ea01020c8c5430081062e272804083131574020417f8aae01020b9c711008100ee146803a82cf01cc485416580e6380a0adc07316150536039829e829701cc3b0413f80e64b62064c073019101c60398686807700ec03882b5044208f2099c0131945017e02f936480bb1cbc02e40fd94160e144f840e79c0a366206eca35163e31f45f4890b190d03463859112819b1cf407140cb847206b407d84110fae48843d882a3011a3b7c16086071111031e26685a50ea24fb429d40c3a6e204aa056c5cd103a1abc9fe40a1846a084a011c4b7006d004e9d8852f0046004c35283c301421c4c06880070d4202b436886c5062e0372056c71324761df405686488027008c0098ab280470f0c06880410e2637ac0508013000e053401180cb07c607dc0f981fb0186031c1d080cd01ce03f40bf8185180a05ba073c52f026503361e180d10142004c003847b08ee182c23940c380460f8c30f402386020f0c06880a107d6248c06680c30786034402080a10026001c66287131bd6059407380232755039e0038cc50c0e1a743328685028a0bac28a860f027d030e1e18cfb2839008e706815b004608dc07380c302961f9a0b2c3c301a20284009800727ca2fdc239415b9c1a4fd49868851026105369d8814d2579053e1668621112d05362ce808082171c4c0dc87608047008c0854015804600520a5c02304c505160119154827f008c1a5413d8046240a09cc02328b104de0118afa8267008c41e413180464f7208dc023023504be0118d02825b008c458412b80462fba093c023188d04960118ac88247008c64c41218046309208ec0231ae1044e0118bd8821b008c5b040f380462652073c02314ad033e0118a3a8187008c52f40b78c1a00da059c423019d01fe01f814e80f31584057406981761342029c2f1171900f64d689a480471c049d8813920b2008c02c829c8047008c01e8053053a04f4086886b107601a403f80f280d3044c03486c929b600f2034c29d00f200f40348521276501e601e8023016603cc09580b700f200f401180b301e60434435883b027a51d42088ed326ae08dc39b8a36816f00f401180b301e6159c06d811281670434435883b027a014c01e807f8462173c20c8529006d01e6029813d021a21ac41d85cf007a106401b85211dbe4d0a01ec29d0e024c3409e810d10d620ec01e82310f06014e39b80231b4100f6086886b102a402401b803d0242010201ec113004603cc1e580c28047044c14e813d007a0ca402980230e260f0c18e80791d0a02cc05b944f00fd01e60898c4b00473aa4092872b0046044c03c855b0e220acc39b921f011501e614e810d10d62054804803726c21b8c01e87d3107621a409e83112682045403c85a51da61cdc3a2841109920be40b04079853a04344359009006e20549b080530e021cdc0b085251ad1008e029803d053a043443588290fc61f4c434834f0902044c020802301ce048c08e84cf0b4a169c395873713a205d49258d9b25fe14fc2ba81e705be0f7c23080790fd5048e01181230e5600f414e810d10d61f4c2899291046e29a2092c73701c5048e14e810d10d61f4c01e8023252208dc40a9009006e01048ac8ae08047) (ReplayFast.packedGroup 6 0x208437490ac80bb098402e805e807b03dc067808d017a181c0618ea9007a0adc03c810b276a03360668bbd1b4e348a066c27f1b4e0332085c08f276901e600c936480d7006407b8b5e807b023407b82b7011a03dc06780bd018600645a4808d007a01e40d6806a807b0234754810b276a010c08b803d132625bc40e87db15bd042e0d68d0b022e317a083c073020d04260d3866d12c5041e514807313da0e145034105a5b645ea053c0a702c103460398a3313ee0e14508404d803202940118049009a034463b8a3905e246a2057c689015e09c207ac0f523520fcc88840f186fa0ddc18e92bc814b01cc07d8082813b002c052809d01e1040e08883d7174903fe003888481fb15bc2bb8004816b02d407140fb835a28e2031cebb00c63e92068c1091a150006068800081f34e14000402f805e000207bcbb50001009e013800081e74bd400040ef96620002075ccbf0001039e37b8000819f1bcc00040c78c660002061c63b000102fe31b8000817b1c3400040bb873a000205cc3cb011502d6039805901f9029e0398059014d02be11690d280a3060c02882a9110a376478a409580021c1c2e88094815b06b4668401f811a007a054c52d0001026639e800580024cfc0028d5d013206e453c4099800214ac00080a126ca23f499f80051aba342c021809914f208dc0bd89bf00aa33b43c1884110861fb43ed832d0d6213aa04cc001267e00146ae8d0b008602849b2934514f200040028d5d18f617ac0b38d65013235aa053c1cd14110286000839f0031024e4b781fd138d023e039804302ed01e633b8d0a80df267492240638ba2041a029c2512292444431191cc809b008c0248ae2806f06b40248a5080673c9c000401980020234019803700321cbc03983d2806f0064039808d0455006600085330032470403783e6803b098400e4019800200640468033831e4cfa00cc001006e48240008019006600dc002804d07e201cc0298305049204fc0c04053809a0fc401b801900c600cc029827500e645ec13c82810bae01c60e291a880c7000400283af0c82421c182805380a623ca00cc0010a660062030d2090001014e51f8dfd04e500ce01b80330eee0ebc0e4903d1362014a019c001006e001402683f100e60c140d780331f19014e0008037000a01340468053028100de000804d011a00dc0d98bb5267d014e01181ad10d900de000851f0002013c02681b707e214ac0cf86ed0b4606e40d88043099613ac40c87b10f6e1f0c2e5803704f613b2027c53300010136000853300dd00fe179805280670bcc17882aa803300641cf80008033000483980190792013c094815d02aa03e40e34019800214ac839803300de0f9c00c803f02aa01f45bc801b009a03bc1a683490e3a1b3c24e85df02d2018408792c104de018c1f881af00e6005a031c07111362f8407a89d680c3000401f807d009a05a4298907300de00cc1f3806117b900fe000851f000203ac83981ff017e0064037870702c614c4814808f06923fdc01f80630346065c0c580791241018e00085312052058c019815901d641cc03783e700c5023e000853102c600cc0ac907300de0f9c3688baf0126018e0308eb3098e00cc03783e712d225ac49b897300e6018a030c06f00660fc4470807300710066000816323ee0004019806f07ce0d2401f81550ee21a9438680c102b21bcc34780610352475403983f10032284a030c03300de0f9c1a880610366131a046c5310001019e039806722f501e62e9808480df0f04019866a802b038c6388a31170a3dfc639400da6ca1cbc3988c73170a0634518400780164cfa000d3b10a4a0002001c4cb0dd21d12000ce8d002a003400193ab27624c34398806f000e333440e8cc50fb601e49b88001016a04e408680fa80f34ec40038cc51de6084a00ac00d0006058409190f7002a04ac75481372762132c3748007198a01bc40994770b461694081406f9d52491409b401582c2000475480e30996049400190f7001a4ec40038cc5016a08e408d93ef015a13ba006d30d2762001c662852f0085000e006800101524ec49868015026201bc9b880031c1a01e40b9817f0f9101e69d88007198a169400a81311d5204dc265821308b24f341d48859103218a40dc87c7130a33ca001d3b1000e33141e38001000501be054800d261a005409893b1000e33147548137078e0004091812b00de3834001c0af014e000c06193f5181205d43ca406f8dd2001c662806f0f920ea40b9406f82fe15dc0634015a762001c6628ea9026e132c1e38001155e01e44308173219e38349fa85a5002a048c09586e90aee05d49288e5307323a5a00ad0cf02e64dc40ba94b302da394a006c00d00de04e4109873127624c341788561000e0bb4662801526e2023c7068a7d0119023e49a93ed0bf502369518007002a33140508145053202e4089406f83be033c092800d046a01bc09580bb1c1a023c04693b12442489c208845701ce39e205dc06f02c2003438780bb0e9a4ec205dc12b024a033c11a812301e602840a28c03276220e43ee932902163a5c05cc52f006502866048457033205d46cb882b12361fec02181b90b9d023e09280cf046a0584037812b054e0afc3e087bf0ff61eb46018e791db60514372804280df0eac006c213014202ec66280b900de02f4093812501e6))) (q (ReplayFast.packedGroup 6 0x4c0ab8147003a00142408021000210e402b815f0049000600480f900b20004004805923a6403c2ca94ec804b002402c8033180206742b4811e804300240278017003a006c02c801302921634002814700420fa4027800900b2004c21880e713be49bc18f80d31bb202240194021802e013c0048059002603e42e8801d003605242c680050166002c24081570002054c83181470ec239940738019015e434c06b81a500f64a4c045809d079a300404f81d5004a16548e9400580120524732804f086a4fa40058005116609c4004805922f609e4a5283e9005609ec7cb401b8012013c00b80590036004c0278e65000e10d200dc009009e005c02c80130012013c00b80f9003601643b08e6501ce0064010816f00c615a404581c30012013c00b80f901ce399402c87610032006c010816f00c615a4772805b0002037c78a84051aea23c41bd800b24ce49c434790d323ae474c2ca80788043002401080290da2039c06b40218012039c95e837a80370024027801700b23994073831d06fa004c07f8270802f0074732804f0012039c02c806d02b205a4839816301be006c389831d123e03ac1be837b0992096c7238271252600b401880ed034a0b3400b8101004201ec0178411115e002c83a93b5011613ac1d8881900722edc4998379029900be0728c9d0a9648ea010c00900b20b34732804f00324fa4022911300160bec8a5401b80120564073801b06f61b2c077401b803a499c94180210902013c839800902b2037c111807d0036177c073827106fa01648bd803502d2399400c818301e60ed4323803903ba1274017869b106e005c029894f0086252a017c0650012016435091d706060b94159887f201d008699f9283009e0074839800902b2037c111807d0036177c02c827122f60194933816302d239941a780f307d2074c3ad81f30072418c017911301c2053c34d91d700ee0b94074802103b100be004805900321c840298017111500a600480e702ae03c200ec00700390096027800900b206d403c9014803b3994027800901ce016400c88630c1600a403f8012801f09c413c4009809e02347328ea9006e002c007813b0032007400480a7016a020c0688043005d007601b80f7001e09d40ac857902a60234732800b003200fc00e9063004a062405c82510209007601f803701ee003c754827522f639140ab815302b20234732800b0b8600f40e3802520ca007402f403f811a0f8201ec013087201a201bc08d267d00ce034819a805f1ba426585730a0500560c480b8800b02b4002401181ee4cfa007c00f019e00bc00a800f01ee0044046803700c239946858ea900324d9401e803f0096012466c8c3f173e00cc672404b978231dc6ac80331a5100f600c8083060a09440a8803d228206f463b403f8ad20f2c3d480a3011500f600c8083060a09440a889dd228100de5188731000900ce021944115bd005639e8014805f030c05e4015802a39940b04015801e03dc0468015056e013c0198ea901c603dc30380c70e723204021823700dd0056035800f809e023401780370016003c7328434801f023400a800f002500de00780370aa500be046803f007a00bc30e403f802215a40468015001e028c00c800b0172015412883e704ea04141f891c0807b03ec017c01100aa0044046801504ea003c05180ab22f60f9c18280c902b623cc13c81b3035e191c2eb8261007e01c4017400f8032003a00ac011011a00640278e651d52058c0b49073007a002c02880150106008c08340159cca0234008804f1d52058c0b4803d001641cc02884350032012c9b28d0b009a03b442f8275238245ec0a0825d0202326c07a8014809b39940468011009e3aa40b18169007a41cc0058051086a012c68581a10032055403e801b006a09cc8bd825d193642ac888900d2292075c5068be28097008c02583e700b9012e83981c70202061c2e183eb23822e6c07e91d2807b41cc0e38019007a03b413a81ff014a45ec01b805501564a3478a8833074a012c51c8211235a1cbc57e404b835a050474340378096013401b81ad0382339a026ca3919ea09845d0404b804601241088a38807b01f4025822302aa41cc0e3803d030601141e5883703a1011600c80a5009a005c022405d82064702022cacf035a2b4201ec305035602e2008ce65007a018401e800b00224ed400c8ea9011a0114039827522f6081c108805d02c605a40498117207608040718da71719017613a803d008a013c039800b0af2017404b88f304f2175c009405d80e6019c02e8095002501760398019030a004a008c08d007a011402e807502c615e4008407982120012008c073009e018400c801100264d94685933b030a08c4016809504e605f203ac04500e6418c02ec03d00c20114046804f00e6006413a917b035a4d9468581172951011601e800b0ed100f60468019007a01cc04180a701a2013c7548043016a49142658813103e2c8c51c80f7003e0824280403d811a00f40278ea900ba0f8402f8d0b00f2369c0a18045037e023c697404581c601140a1405f87c200649da81cb26ca023c066405d809e00f4046801904ea45ec01293b500ba045c500405d896a52a2012d17b1d52006402f805d276a01d40e58043004a473c431817c80bf0064303805d276a01d49b28043022e05e4a54896912e6) (q (ReplayFast.packedGroup 5 0x67328d5b02c200640088015000208dc0018005006e4314003804f008606e400d89910b4a059c73c906912ea20e403d87ad010241043d54007809e3994008801900aa000c6ad8001006e431411b8161008606e400b8bf117d653640038024800b399411b81610c0e02fc06180430036264c02a801717d9000e00c80051cca00346ad8019000208dc00881610ad201545f4800f0fae1ec4001804303723ee401080db1589000e0018c8c800b0034646801300071cbc0548c728003004400c800d000228d46ad8e65006e43140b0801f146e24e42d281170006144418880050ac2286404089d68003004400c8d5b00aa008c0008037218a007c51b8891143216941888003022a007471e89d6800739940b080091d52000a011c00d1469005634980368023013c0468010802739940b08043001a356c51a898f0372006a008c019006e00440118e92802339940b08043001a356c6398c3f017e431463a80110026262c34e8a31002a19940dc88ca802739940b08117026a28c2008ce6518ea000446b81611ab62b0411c8011002641a408a801d131604049a24019990a02349b9400d801a002c0469374801b009c0038019001a2e4439e808d016100362f1808d0019000e07180030fa100660278d5b0052006475481ce8033010c05b85a3003e08dc00c40299ab60c3c0ed400b801600da00ac1730029009e73293b4804b02349b2804f004e1cc45b18a05171606e40b34019921e0062002c0050195008600280dc803b0014023401b800a05ea00cc0050d65005e0028b86802700145794011800a4cea007c00525210026002832e800305ac000400781760002002c383000302340088ea9003600240a4804f002e03e402c87611cca004c00280010b86001c25684350c8e01ec496849901b238d2000c01b02a6013c0048059002e418c0098157028e05243b08e6501ce003c21a84810002380402b849301aa057c18e8024801f001406080c50036054c027800900b2005c831801302ae051c07c8761003a3994073800b0ba231a400784810166034c00080851c02124c0d284b30082022c34481bb09823c82007ce65009e4fa400788b2800b006c0a9804f0012016400b90630026055c0a3814901f21d8473280e700321634002831d0122008421a809b0016174402b936501d600040d28023009204046858117137900860048059002e1d84027801301ce001418e801b029216340a9906302ae051c00e8e650902015400080871c02015c24980d51b4602042df800b060a3c8432e83a50042452c8cc803b2355008600480590f8a01e47ce40058012006c0a4858d02a6013c02c801720c6) (ReplayFast.packedGroup 0 0x2780a10016023400087310131)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37380 : (runProg 6 (evenMask 217) (s37380,get4 s37380 0) p37380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h35 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h118 h127
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37380 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z6982,(R u1 Z4 1)⟩,⟨Z774,(R (R Z5087 u84 84) u127 127),Z774,Z774⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨(R Z2663 u99 99),Z6120,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3918,Z7178,(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R (R Z5182 u84 84) u127 127),Z976,Z976⟩,⟨Z1924,(R Z5640 u96 96),Z1924,Z1924⟩,⟨Z2852,Z6328,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),Z4584,(R Z7423 u85 85),(R u65 Z415 65)⟩,⟨Z1224,(R Z5314 u96 96),Z1224,Z1224⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5752 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3071,(R (R Z6602 u35 35) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z624,(R Z4979 u96 96),Z7602,Z624⟩,⟨Z1393,(R Z5434 u96 96),Z1393,Z1393⟩,⟨Z2431,Z5866,Z2431,Z2431⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R (R Z7020 u35 35) u99 99),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5112 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z5584,Z1741,Z1741⟩,⟨Z2679,Z6170,Z2679,Z2679⟩⟩,⟨⟨Z291,(R Z4183 u84 84),(R Z7237 u85 85),Z291⟩,⟨Z996,(R Z5207 u127 127),Z996,Z996⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5662 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6392,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z4700,Z7466,(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z5348 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2279 108),(R Z5795 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 Z3219 64),Z6702,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z652,Z5010,(R (R (R Z7667 u35 35) u85 85) u99 99),Z652⟩,⟨(R (R Z1442 u84 84) u96 96),Z5461,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2507,Z5980,Z2507,Z2507⟩,⟨Z3489,Z6853,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,Z7080,(R u1 Z41 1)⟩,⟨Z895,(R Z5128 u84 84),Z895,Z895⟩,⟨Z1818,(R Z5602 u96 96),Z1818,Z1818⟩,⟨Z2706,Z6232,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z4380,Z7293,(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5240 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z2053 40),Z5695,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2955 121),(R Z6452 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4919 u84 84),Z7512,(R Z518 u12 12)⟩,⟨Z1328,(R Z5396 u127 127),Z1328,Z1328⟩,⟨Z2323,(R Z5822 u127 127),Z2323,Z2323⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨Z692,Z5044,(R (R Z7734 u35 35) u99 99),Z692⟩,⟨(R u126 Z1533 126),Z5491,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2563,Z6030,Z2563,Z2563⟩,⟨Z3530,(R (R Z6910 u35 35) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7127,(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z5156 u84 84) u127 127),Z926,Z926⟩,⟨Z1894,(R Z5620 u96 96),Z1894,Z1894⟩,⟨(R (R Z2769 u85 85) u118 118),Z6288,(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4456 u96 96),Z7353,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5730,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4952,(R (R Z7550 u35 35) u99 99),(R u76 Z586 76)⟩,⟨Z1373,(R Z5417 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z5844,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6779,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z5069 u84 84),(R (R Z7780 u35 35) u99 99),(R u7 Z720 7)⟩,⟨Z1579,(R Z5512 u96 96),Z1579,Z1579⟩,⟨(R Z2612 u118 118),(R (R Z6074 u35 35) u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3679,Z6991,(R u1 Z11 1)⟩,⟨(R Z783 u12 12),(R Z5092 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),Z5561,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,Z6132,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,Z7192,(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R (R Z5186 u84 84) u127 127),Z980,Z980⟩,⟨(R u40 Z1937 40),(R Z5644 u96 96),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6344,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4648 u127 127),Z7434,(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5324,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2221 108),Z5772,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u108 Z3107 108),Z6622,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z629,(R Z4983 u96 96),(R (R Z7615 u35 35) u99 99),Z629⟩,⟨Z1398,(R Z5438 u96 96),Z1398,Z1398⟩,⟨(R Z2450 u127 127),(R Z5871 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3441,(R Z6819 u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7046 u35 35) u99 99),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R Z5116 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,(R Z5588 u96 96),Z1751,Z1751⟩,⟨Z2683,Z6180,Z2683,Z2683⟩⟩,⟨⟨Z295,Z4200,Z7247,Z295⟩,⟨Z1038,Z5220,Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5672,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6402 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4718 u127 127),(R (R Z7473 u35 35) u99 99),(R u76 Z478 76)⟩,⟨Z1288,Z5356,Z1288,Z1288⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5799,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3237 u61 61),Z6713,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z663,(R Z5020 u127 127),Z7689,Z663⟩,⟨Z1464,Z5471,Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z5990,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R (R Z6863 u35 35) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,Z7086,(R u1 Z45 1)⟩,⟨Z908,(R Z5135 u84 84),Z908,Z908⟩,⟨(R u40 Z1837 40),(R (R Z5607 u96 96) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2716 u84 84),Z6242,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4393,(R (R Z7300 u35 35) u99 99),(R u71 Z329 71)⟩,⟨Z1119,(R Z5245 u96 96),Z1119,Z1119⟩,⟨Z2083,(R Z5701 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2959 121),(R (R (R Z6468 u35 35) u85 85) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4926,Z7523,(R u76 Z525 76)⟩,⟨Z1338,Z5400,Z1338,Z1338⟩,⟨Z2336,Z5832,Z2336,Z2336⟩,⟨Z3324,Z6746,Z3324,Z3324⟩⟩,⟨⟨Z700,Z5049,(R (R Z7741 u35 35) u99 99),Z700⟩,⟨(R u126 Z1545 126),(R Z5498 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6040,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3546,(R Z6920 u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7137,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R (R Z5164 u84 84) u127 127),Z942,Z942⟩,⟨Z1900,(R Z5628 u96 96),Z1900,Z1900⟩,⟨Z2827,Z6298,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4466 u96 96) u127 127),Z7360,(R u71 Z363 71)⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2136,Z5734,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R (R Z6542 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4957,(R Z7569 u85 85),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1378,Z5421,Z1378,Z1378⟩,⟨(R u126 Z2394 126),Z5848,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z6784,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u84 84) u96 96),(R (R Z7800 u35 35) u99 99),(R u71 Z733 71)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5516 u96 96),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2635,Z6090,Z2635,Z2635⟩,⟨Z3595,Z6958,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z6995,(R u1 Z17 1)⟩,⟨(R u76 Z791 76),(R Z5096 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1712,(R Z5565 u127 127),Z1712,Z1712⟩,⟨Z2671,(R (R Z6142 u35 35) u99 99),Z2671,Z2671⟩⟩,⟨⟨Z268,(R (R Z4137 u84 84) u96 96),Z7202,Z268⟩,⟨Z985,(R Z5190 u84 84),Z985,Z985⟩,⟨Z1959,(R Z5648 u96 96),Z1959,Z1959⟩,⟨(R (R Z2877 u87 87) u127 127),Z6360,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,Z7445,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5340 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2271 108),(R Z5778 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6644 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z638,(R Z4987 u96 96),(R Z7633 u85 85),Z638⟩,⟨Z1405,(R (R Z5442 u96 96) u127 127),Z1405,Z1405⟩,⟨Z2454,Z5958,Z2454,Z2454⟩,⟨Z3447,(R (R Z6832 u35 35) u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7058,(R u65 Z33 65)⟩,⟨Z864,(R (R Z5120 u84 84) u96 96),Z864,Z864⟩,⟨Z1757,(R Z5593 u96 96),Z1757,Z1757⟩,⟨Z2693,Z6192,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z304 7),Z4308,Z7255,(R u7 Z304 7)⟩,⟨Z1049,Z5227,Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z5683,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6412,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4732 u127 127),Z7491,(R u76 Z482 76)⟩,⟨(R Z1312 u58 58),(R Z5372 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5809,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6720,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z679,(R Z5028 u127 127),Z7697,Z679⟩,⟨Z1476,Z5479,Z1476,Z1476⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z6881,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,Z7093,(R u65 Z65 65)⟩,⟨(R Z912 u84 84),(R Z5141 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1860,(R Z5611 u96 96),Z1860,Z1860⟩,⟨Z2735,Z6254,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4416,Z7318,(R u7 Z335 7)⟩,⟨(R (R Z1127 u85 85) u118 118),Z5265,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u57 Z2097 57),(R Z5706 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z6490 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4933,Z7530,(R u76 Z574 76)⟩,⟨Z1346,(R Z5407 u127 127),Z1346,Z1346⟩,⟨Z2345,(R Z5836 u127 127),Z2345,Z2345⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩,⟨⟨Z704,(R Z5053 u127 127),(R (R Z7748 u35 35) u99 99),Z704⟩,⟨Z1554,Z5504,Z1554,Z1554⟩,⟨Z2589,Z6048,Z2589,Z2589⟩,⟨Z3563,Z6932,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,Z7149,(R Z162 u12 12)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5173 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1908,(R Z5632 u96 96),Z1908,Z1908⟩,⟨Z2836,Z6308,Z2836,Z2836⟩⟩,⟨⟨(R Z386 u104 104),Z4496,(R (R Z7381 u35 35) u99 99),(R Z386 u104 104)⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5741,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6560,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4964,Z7578,Z599⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨Z2404,(R Z5852 u127 127),Z2404,Z2404⟩,⟨Z3386,Z6793,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z5079 u84 84),(R (R Z7821 u35 35) u99 99),(R u71 Z742 71)⟩,⟨Z1612,(R (R Z5520 u96 96) u127 127),Z1612,Z1612⟩,⟨Z2644,Z6100,Z2644,Z2644⟩,⟨Z3611,Z6968,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R (R Z7002 u35 35) u99 99),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R (R Z5102 u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1724,(R Z5580 u127 127),Z1724,Z1724⟩,⟨Z2675,Z6160,Z2675,Z2675⟩⟩,⟨⟨Z286,(R Z4151 u84 84),Z7225,Z286⟩,⟨Z989,Z5201,Z989,Z989⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5652 u96 96) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u64 (R u40 Z2898 40) 64),(R (R Z6374 u35 35) u99 99),(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4672 u127 127),(R (R Z7454 u35 35) u99 99),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5344 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5785 u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3205 126),(R (R Z6652 u35 35) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,Z4996,(R (R (R Z7645 u35 35) u85 85) u99 99),Z647⟩,⟨(R u76 Z1423 76),(R Z5453 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2481 108),Z5968,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3469,Z6845,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,Z7069,(R u1 Z37 1)⟩,⟨Z882,(R (R Z5124 u84 84) u96 96),Z882,Z882⟩,⟨Z1761,(R Z5598 u96 96),Z1761,Z1761⟩,⟨Z2698,(R (R Z6206 u35 35) u99 99),Z2698,Z2698⟩⟩,⟨⟨(R u7 Z317 7),Z4348,(R (R Z7265 u35 35) u99 99),(R u7 Z317 7)⟩,⟨Z1082,(R Z5236 u96 96),Z1082,Z1082⟩,⟨(R u40 Z2042 40),Z5691,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z491,(R (R Z4908 u84 84) u96 96),Z7499,Z491⟩,⟨Z1317,Z5383,Z1317,Z1317⟩,⟨Z2310,(R Z5816 u127 127),Z2310,Z2310⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6725,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z684,Z5037,(R (R Z7712 u35 35) u99 99),Z684⟩,⟨Z1496,Z5486,Z1496,Z1496⟩,⟨(R u121 Z2550 121),Z6008,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7117 u85 85),(R u65 Z69 65)⟩,⟨(R Z916 u84 84),(R (R Z5147 u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1879,(R (R Z5616 u96 96) u127 127),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6266 u35 35) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4442 u96 96),(R Z7332 u85 85),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6506 u35 35) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4939 u96 96),Z7543,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1363,Z5413,Z1363,Z1363⟩,⟨(R u126 Z2380 126),Z5840,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6764,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),(R Z5064 u84 84),Z7757,(R u7 Z713 7)⟩,⟨Z1568,(R Z5508 u127 127),Z1568,Z1568⟩,⟨(R Z2607 u118 118),(R Z6056 u85 85),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3569,(R (R Z6939 u35 35) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3875,(R (R Z7157 u35 35) u99 99),(R Z166 u12 12)⟩,⟨Z972,(R (R Z5177 u84 84) u127 127),Z972,Z972⟩,⟨Z1920,(R Z5636 u96 96),Z1920,Z1920⟩,⟨Z2842,Z6316,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z398 1),(R Z4510 u127 127),Z7409,(R u1 Z398 1)⟩,⟨Z1203,(R Z5309 u127 127),Z1203,Z1203⟩,⟨(R u108 Z2177 108),Z5748,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,Z4971,Z7588,Z618⟩,⟨Z1389,(R Z5430 u127 127),Z1389,Z1389⟩,⟨Z2423,(R Z5859 u127 127),Z2423,Z2423⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R Z5083 u84 84),(R (R Z7832 u35 35) u99 99),(R u71 Z749 71)⟩,⟨Z1623,Z5540,Z1623,Z1623⟩,⟨Z2657,Z6112,Z2657,Z2657⟩,⟨Z3661,(R Z6974 u85 85),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,Z6983,(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z5088 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5552,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u99 99),(R Z6122 u85 85),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3947,Z7179,(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,(R Z5183 u84 84),Z977,Z977⟩,⟨(R u40 Z1925 40),(R Z5641 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2854,Z6338,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),Z4594,(R Z7424 u85 85),(R u65 Z418 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5319,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2212 u44 44),Z5759,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3089 64),(R (R Z6604 u35 35) u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z625,(R Z4980 u96 96),Z7603,Z625⟩,⟨Z1394,(R Z5435 u96 96),Z1394,Z1394⟩,⟨Z2440,(R Z5868 u127 127),Z2440,Z2440⟩,⟨Z3427,(R (R Z6811 u35 35) u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3721,(R (R Z7021 u35 35) u99 99),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R Z5585 u127 127),Z1744,Z1744⟩,⟨Z2680,Z6172,Z2680,Z2680⟩⟩,⟨⟨Z292,(R Z4184 u84 84),Z7238,Z292⟩,⟨Z1025,Z5208,Z1025,Z1025⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5666,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6394,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4704,(R (R Z7468 u35 35) u99 99),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),(R Z5349 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2280 108),Z5796,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 Z3220 64),Z6704,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z653,(R Z5011 u127 127),(R (R (R Z7671 u35 35) u85 85) u99 99),Z653⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z5984 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z6854,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,Z7082,(R u1 Z42 1)⟩,⟨Z897,(R Z5131 u84 84),Z897,Z897⟩,⟨(R u40 Z1830 40),(R Z5603 u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2709,Z6234,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z324 71),Z4384,Z7294,(R u71 Z324 71)⟩,⟨Z1113,(R Z5241 u96 96),Z1113,Z1113⟩,⟨(R u40 Z2054 40),Z5696,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2956 121),(R Z6456 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R (R Z4920 u84 84) u127 127),Z7513,Z519⟩,⟨Z1331,Z5397,Z1331,Z1331⟩,⟨Z2330,(R Z5827 u127 127),Z2330,Z2330⟩,⟨Z3320,Z6737,Z3320,Z3320⟩⟩,⟨⟨Z695,Z5045,Z7738,Z695⟩,⟨(R u126 Z1535 126),Z5492,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2564,Z6032,Z2564,Z2564⟩,⟨Z3531,Z6915,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R (R Z7130 u35 35) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R Z5157 u84 84),Z938,Z938⟩,⟨Z1895,(R Z5623 u96 96),Z1895,Z1895⟩,⟨(R (R Z2770 u85 85) u118 118),Z6292,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4462 u96 96),Z7354,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1146 7),Z5295,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5731 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6534,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4953 u96 96),(R (R Z7551 u35 35) u99 99),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1374,(R Z5418 u96 96),Z1374,Z1374⟩,⟨(R u126 Z2390 126),Z5845,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6780,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R (R Z7781 u35 35) u99 99),(R u7 Z722 7)⟩,⟨Z1591,(R Z5513 u96 96),Z1591,Z1591⟩,⟨Z2613,(R (R Z6076 u35 35) u99 99),Z2613,Z2613⟩,⟨Z3591,Z6951,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z6992,(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R Z5093 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6134,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,Z7193,(R u71 (R u65 Z233 65) 71)⟩,⟨Z981,(R Z5187 u84 84),Z981,Z981⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5645 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u87 87),Z6346,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z427 65),Z4650,(R (R Z7437 u35 35) u99 99),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5325,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2222 108),(R Z5773 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u108 Z3117 108),(R (R Z6630 u35 35) u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z631,(R Z4984 u96 96),(R (R Z7616 u35 35) u99 99),Z631⟩,⟨Z1399,(R Z5439 u96 96),Z1399,Z1399⟩,⟨(R Z2451 u127 127),(R Z5872 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3443,(R (R (R Z6822 u35 35) u85 85) u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7051,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5117 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5589 u96 96),Z1752,Z1752⟩,⟨Z2684,Z6182,Z2684,Z2684⟩⟩,⟨⟨Z296,(R Z4201 u96 96),Z7249,Z296⟩,⟨Z1044,(R Z5221 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5673,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6404 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4724,Z7477,(R u76 Z479 76)⟩,⟨Z1302,Z5357,Z1302,Z1302⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5800,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6715,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5022,(R (R Z7690 u35 35) u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z5992,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R (R Z6866 u35 35) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3791,Z7087,(R u65 Z62 65)⟩,⟨Z909,(R Z5136 u84 84),Z909,Z909⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5608 u96 96),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R Z2717 u84 84),Z6244,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4405,Z7307,(R u71 Z331 71)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R Z5246 u96 96) u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u57 Z2086 57),Z5703,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),(R Z6472 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4927,(R (R Z7524 u35 35) u99 99),(R u76 Z529 76)⟩,⟨Z1339,Z5401,Z1339,Z1339⟩,⟨Z2339,Z5833,Z2339,Z2339⟩,⟨Z3326,Z6749,Z3326,Z3326⟩⟩,⟨⟨Z701,(R Z5050 u127 127),Z7742,Z701⟩,⟨(R u126 Z1546 126),Z5500,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2584 u58 58),Z6042,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3547,Z6922,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R (R Z7138 u35 35) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5170 u84 84),Z943,Z943⟩,⟨Z1902,(R Z5629 u96 96),Z1902,Z1902⟩,⟨Z2828,Z6300,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4467 u96 96) u127 127),Z7367,(R u71 Z365 71)⟩,⟨Z1183,Z5301,Z1183,Z1183⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5736,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z6544 u35 35) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4959,(R (R (R Z7571 u35 35) u85 85) u99 99),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1379,Z5422,Z1379,Z1379⟩,⟨Z2396,(R Z5849 u127 127),Z2396,Z2396⟩,⟨Z3382,(R (R Z6786 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z5076 u84 84),(R (R Z7801 u35 35) u99 99),(R u71 Z736 71)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5517 u96 96),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R Z2637 u35 35),Z6092,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3608,Z6962,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z6999,(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z5097 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1713,(R Z5571 u127 127),Z1713,Z1713⟩,⟨Z2672,(R (R Z6144 u35 35) u99 99),Z2672,Z2672⟩⟩,⟨⟨Z269,(R (R Z4140 u84 84) u96 96),Z7205,Z269⟩,⟨Z986,(R (R Z5191 u84 84) u127 127),Z986,Z986⟩,⟨Z1968,(R (R Z5649 u96 96) u127 127),Z1968,Z1968⟩,⟨Z2878,Z6362,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4668,(R (R Z7446 u35 35) u99 99),Z436⟩,⟨(R u57 Z1248 57),(R Z5341 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5781,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6646 u35 35) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z641,(R Z4988 u96 96),(R Z7634 u85 85),Z641⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R u64 (R u40 Z2462 40) 64),Z5960,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z7059,(R u65 Z34 65)⟩,⟨Z875,(R (R Z5121 u84 84) u96 96),Z875,Z875⟩,⟨Z1758,(R Z5595 u96 96),Z1758,Z1758⟩,⟨Z2694,Z6196,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z314 7),Z4316,(R (R Z7258 u35 35) u99 99),(R u7 Z314 7)⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R (R Z2024 u99 99) u104 104),Z5685,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6416,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z483,(R Z4904 u84 84),Z7492,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),Z5375,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5810 u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6721,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z680,Z5034,Z7704,Z680⟩,⟨Z1479,(R Z5480 u127 127),Z1479,Z1479⟩,⟨(R u121 Z2544 121),Z6000,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3515,Z6887,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R (R Z7100 u35 35) u99 99),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z5142 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1864 108),(R Z5612 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6256,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4420 u127 127),(R Z7320 u85 85),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),Z5266,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2099 57),(R Z5707 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),(R Z6492 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4934,Z7531,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1347,Z5409,Z1347,Z1347⟩,⟨Z2346,(R Z5837 u127 127),Z2346,Z2346⟩,⟨Z3351,Z6754,Z3351,Z3351⟩⟩,⟨⟨Z705,Z5054,(R (R Z7751 u35 35) u99 99),Z705⟩,⟨Z1557,(R Z5505 u127 127),Z1557,Z1557⟩,⟨Z2590,Z6050,Z2590,Z2590⟩,⟨Z3564,Z6933,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,(R (R Z7152 u35 35) u99 99),(R Z163 u12 12)⟩,⟨(R Z967 u84 84),(R Z5174 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5633 u96 96),Z1911,Z1911⟩,⟨Z2837,Z6310,Z2837,Z2837⟩⟩,⟨⟨Z387,Z4504,Z7398,Z387⟩,⟨Z1195,(R Z5306 u127 127),Z1195,Z1195⟩,⟨(R u108 Z2164 108),(R Z5742 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3046 121),Z6562,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,(R Z4965 u127 127),(R (R Z7581 u35 35) u99 99),Z606⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨Z2407,Z5854,Z2407,Z2407⟩,⟨Z3388,Z6795,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z5080 u84 84),(R (R Z7822 u35 35) u99 99),(R u71 Z745 71)⟩,⟨Z1614,Z5530,Z1614,Z1614⟩,⟨Z2646,Z6106,Z2646,Z2646⟩,⟨Z3613,(R Z6971 u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7007,(R u65 Z22 65)⟩,⟨(R Z808 u96 96),(R Z5105 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1726,Z5581,Z1726,Z1726⟩,⟨Z2676,Z6162,Z2676,Z2676⟩⟩,⟨⟨Z287,(R Z4162 u84 84),(R Z7227 u85 85),Z287⟩,⟨Z990,Z5204,Z990,Z990⟩,⟨(R Z1975 u118 118),Z5656,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2911,(R (R Z6376 u35 35) u99 99),Z2911,Z2911⟩⟩,⟨⟨(R Z462 u12 12),Z4676,Z7458,(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5345 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2276 108),(R Z5788 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3206 126),Z6664,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z649,Z5000,(R Z7650 u85 85),Z649⟩,⟨Z1424,Z5455,Z1424,Z1424⟩,⟨(R u108 Z2487 108),Z5972,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3470,Z6846,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z7072,(R u1 Z38 1)⟩,⟨Z885,(R (R Z5125 u84 84) u96 96),Z885,Z885⟩,⟨Z1762,(R Z5599 u96 96),Z1762,Z1762⟩,⟨Z2700,(R (R Z6208 u35 35) u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),Z4352,(R (R Z7276 u35 35) u99 99),(R u71 Z318 71)⟩,⟨Z1088,(R Z5237 u96 96),Z1088,Z1088⟩,⟨(R u40 Z2044 40),(R Z5692 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2952 121),Z6440,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4909 u84 84),(R Z7502 u85 85),Z493⟩,⟨Z1322,Z5388,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6729,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z686,Z5038,(R (R Z7716 u35 35) u99 99),Z686⟩,⟨(R Z1497 u85 85),(R Z5487 u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u121 Z2551 121),Z6020,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,Z6893,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7118,(R u65 Z70 65)⟩,⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨Z1885,(R Z5617 u96 96),Z1885,Z1885⟩,⟨Z2757,(R (R Z6268 u35 35) u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R Z4443 u96 96),(R (R (R Z7336 u35 35) u85 85) u99 99),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5284 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6508 u35 35) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4946,Z7544,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1368,(R Z5414 u127 127),Z1368,Z1368⟩,⟨(R u126 Z2382 126),Z5841,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z6765,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R Z5065 u84 84),Z7768,(R u7 Z714 7)⟩,⟨Z1574,(R Z5509 u96 96),Z1574,Z1574⟩,⟨(R Z2608 u118 118),Z6060,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3570,Z6944,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3880,Z7170,(R u76 Z185 76)⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨Z1921,(R (R Z5637 u96 96) u127 127),Z1921,Z1921⟩,⟨Z2843,Z6318,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z402 1),Z4524,Z7414,(R u1 Z402 1)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨Z2187,(R Z5749 u127 127),Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z6592,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,Z4975,(R (R Z7590 u35 35) u99 99),Z620⟩,⟨Z1390,(R Z5431 u96 96),Z1390,Z1390⟩,⟨Z2425,Z5860,Z2425,Z2425⟩,⟨Z3415,Z6804,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R Z5084 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1624 64),(R Z5541 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2660 u99 99),Z6114,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3663,(R (R (R Z6975 u35 35) u85 85) u99 99),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R (R Z6985 u35 35) u99 99),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R (R Z5089 u84 84) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5558 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u99 99),(R Z6124 u85 85),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R (R Z7181 u35 35) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z978,(R Z5184 u84 84),Z978,Z978⟩,⟨(R u40 Z1928 40),(R (R Z5642 u96 96) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2857,Z6340,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z4616,(R (R (R Z7427 u35 35) u85 85) u99 99),(R u65 Z421 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5320,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5766,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6606,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z626,(R Z4981 u96 96),(R (R Z7605 u35 35) u99 99),Z626⟩,⟨Z1395,(R Z5436 u96 96),Z1395,Z1395⟩,⟨(R Z2448 u127 127),Z5869,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3428,Z6815,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7034,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5114 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z5586 u127 127),Z1746,Z1746⟩,⟨Z2681,Z6174,Z2681,Z2681⟩⟩,⟨⟨Z293,(R (R Z4186 u84 84) u127 127),(R (R Z7241 u35 35) u99 99),Z293⟩,⟨Z1027,(R Z5209 u96 96),Z1027,Z1027⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5670,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6396,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z472,(R Z4708 u127 127),(R (R Z7471 u35 35) u99 99),Z472⟩,⟨(R u121 Z1280 121),(R Z5350 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5797,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 Z3221 64),Z6708,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z654,Z5018,(R (R (R Z7672 u35 35) u85 85) u99 99),Z654⟩,⟨Z1458,(R Z5463 u127 127),Z1458,Z1458⟩,⟨(R u57 Z2512 57),Z5986,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z6855,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,Z7084,(R u1 Z43 1)⟩,⟨Z899,(R Z5132 u84 84),Z899,Z899⟩,⟨(R u40 Z1831 40),(R Z5605 u96 96),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2714 u84 84),Z6236,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),Z4388,Z7297,(R u71 Z326 71)⟩,⟨Z1114,(R Z5242 u96 96),Z1114,Z1114⟩,⟨(R u40 Z2055 40),(R Z5697 u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2957 121),(R Z6460 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4921,(R (R Z7515 u35 35) u99 99),(R u76 Z520 76)⟩,⟨Z1336,Z5398,Z1336,Z1336⟩,⟨Z2332,Z5830,Z2332,Z2332⟩,⟨Z3321,Z6738,Z3321,Z3321⟩⟩,⟨⟨Z696,(R Z5046 u127 127),Z7739,Z696⟩,⟨(R u126 Z1536 126),(R Z5493 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z6036,Z2576,Z2576⟩,⟨Z3534,Z6918,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,Z7134,(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5158 u84 84),Z940,Z940⟩,⟨Z1898,(R (R Z5624 u96 96) u127 127),Z1898,Z1898⟩,⟨Z2825,Z6294,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4463 u96 96),(R (R Z7355 u35 35) u99 99),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5297 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6536,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4954,Z7564,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1375,Z5419,Z1375,Z1375⟩,⟨(R u126 Z2391 126),(R Z5846 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,Z6782,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5072 u84 84) u127 127),Z7794,(R u7 Z723 7)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5514 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2620,Z6078,Z2620,Z2620⟩,⟨Z3593,Z6956,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z6993,(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z5094 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z5563,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z6136,Z2669,Z2669⟩⟩,⟨⟨Z247,(R Z4128 u84 84),(R (R Z7195 u35 35) u99 99),Z247⟩,⟨Z982,(R Z5188 u84 84),Z982,Z982⟩,⟨Z1955,(R (R Z5646 u96 96) u127 127),Z1955,Z1955⟩,⟨(R (R Z2875 u87 87) u127 127),Z6348,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4656,Z7443,(R u65 Z428 65)⟩,⟨Z1235,(R Z5326 u127 127),Z1235,Z1235⟩,⟨Z2234,Z5776,Z2234,Z2234⟩,⟨(R Z3119 u128 128),(R (R Z6632 u35 35) u99 99),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z632,(R Z4985 u96 96),(R (R Z7617 u35 35) u99 99),Z632⟩,⟨Z1401,(R Z5440 u96 96),Z1401,Z1401⟩,⟨(R Z2452 u127 127),Z5954,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3445,Z6829,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7054,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5118 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,(R Z5591 u96 96),Z1754,Z1754⟩,⟨Z2685,Z6184,Z2685,Z2685⟩⟩,⟨⟨Z297,Z4248,(R (R Z7250 u35 35) u99 99),Z297⟩,⟨Z1046,(R Z5222 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5679 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4730 u127 127),Z7486,(R u76 Z480 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5361,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R Z5801 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6716,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5026,Z7694,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5474,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z5994,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,(R (R Z6867 u35 35) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R (R Z7088 u35 35) u99 99),(R u65 Z63 65)⟩,⟨Z910,(R (R Z5137 u84 84) u127 127),Z910,Z910⟩,⟨(R u108 Z1858 108),(R Z5609 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2718 u84 84),(R Z6248 u85 85),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4408,Z7310,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5257 u127 127),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5704 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z6484 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,Z4929,Z7528,Z545⟩,⟨Z1340,(R Z5402 u127 127),Z1340,Z1340⟩,⟨Z2342,(R Z5834 u127 127),Z2342,Z2342⟩,⟨Z3328,Z6751,Z3328,Z3328⟩⟩,⟨⟨Z702,Z5051,Z7745,Z702⟩,⟨(R Z1547 u96 96),Z5501,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3548,Z6923,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R (R Z7145 u35 35) u99 99),Z141⟩,⟨Z958,(R (R Z5171 u84 84) u127 127),Z958,Z958⟩,⟨Z1903,(R Z5630 u96 96),Z1903,Z1903⟩,⟨Z2830,(R Z6302 u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4468 u96 96) u127 127),(R (R Z7370 u35 35) u99 99),(R u71 Z366 71)⟩,⟨Z1184,(R Z5302 u127 127),Z1184,Z1184⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5737 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6548,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4960,(R Z7572 u85 85),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨Z2401,Z5850,Z2401,Z2401⟩,⟨Z3384,Z6790,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z5077 u84 84),(R (R Z7802 u35 35) u99 99),(R u71 Z739 71)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5518 u96 96),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2640,Z6096,Z2640,Z2640⟩,⟨Z3609,(R (R Z6964 u35 35) u99 99),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7000,(R u65 Z19 65)⟩,⟨(R u76 Z797 76),(R Z5100 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1718,(R Z5576 u127 127),Z1718,Z1718⟩,⟨Z2673,Z6146,Z2673,Z2673⟩⟩,⟨⟨Z270,(R Z4144 u84 84),Z7206,Z270⟩,⟨Z987,(R (R Z5192 u84 84) u127 127),Z987,Z987⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5650 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u40 Z2888 40),Z6368,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z440,(R Z4670 u127 127),Z7451,Z440⟩,⟨(R u121 Z1265 121),(R Z5342 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2273 108),(R Z5782 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3198 126),(R (R Z6648 u35 35) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z644,(R Z4989 u96 96),(R Z7635 u85 85),Z644⟩,⟨Z1409,Z5451,Z1409,Z1409⟩,⟨(R u40 Z2463 40),Z5962,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3456,Z6839,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7061 u35 35) u99 99),Z35⟩,⟨Z877,(R (R Z5122 u84 84) u96 96),Z877,Z877⟩,⟨Z1759,(R Z5596 u96 96),Z1759,Z1759⟩,⟨Z2695,Z6200,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z315 7),(R Z4319 u96 96),Z7262,(R u7 Z315 7)⟩,⟨Z1077,(R Z5234 u127 127),Z1077,Z1077⟩,⟨(R u40 Z2035 40),(R Z5686 u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2949 121),(R (R Z6422 u35 35) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,(R Z4905 u84 84),(R (R Z7494 u35 35) u99 99),Z485⟩,⟨(R (R Z1314 u30 30) u58 58),Z5380,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2289 108),Z5812,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6722,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z681,(R Z5035 u127 127),(R (R Z7705 u35 35) u99 99),Z681⟩,⟨Z1485,Z5481,Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R (R Z6002 u35 35) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,(R Z7107 u85 85),(R u65 Z67 65)⟩,⟨(R Z914 u84 84),(R Z5145 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5613 u96 96),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6260,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4440 u96 96),(R (R Z7325 u35 35) u99 99),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5267 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z5715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6496,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4935,(R (R Z7539 u35 35) u99 99),(R u76 Z577 76)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨Z2347,Z5838,Z2347,Z2347⟩,⟨Z3352,(R (R Z6757 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R Z5056 u127 127),(R (R Z7752 u35 35) u99 99),(R u7 Z707 7)⟩,⟨Z1560,Z5506,Z1560,Z1560⟩,⟨Z2596,Z6052,Z2596,Z2596⟩,⟨Z3566,Z6936,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3866,(R (R Z7155 u35 35) u99 99),Z164⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5175 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1914,(R Z5634 u96 96),Z1914,Z1914⟩,⟨Z2838,Z6312,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),Z4506,Z7401,(R u1 Z389 1)⟩,⟨Z1197,Z5307,Z1197,Z1197⟩,⟨Z2171,Z5744,Z2171,Z2171⟩,⟨(R u121 Z3047 121),(R (R Z6574 u35 35) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,(R Z4966 u96 96),Z7582,Z609⟩,⟨Z1387,Z5427,Z1387,Z1387⟩,⟨Z2412,Z5855,Z2412,Z2412⟩,⟨Z3390,Z6796,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z5081 u84 84),(R (R Z7830 u35 35) u99 99),(R u71 Z746 71)⟩,⟨(R u64 Z1615 64),(R Z5531 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2648,Z6108,Z2648,Z2648⟩,⟨Z3620,(R Z6972 u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R Z7009 u35 35) u99 99),(R u65 Z23 65)⟩,⟨Z811,(R Z5107 u84 84),Z811,Z811⟩,⟨Z1729,Z5582,Z1729,Z1729⟩,⟨Z2677,Z6166,Z2677,Z2677⟩⟩,⟨⟨Z288,(R Z4168 u84 84),(R (R (R Z7231 u35 35) u85 85) u99 99),Z288⟩,⟨Z992,Z5205,Z992,Z992⟩,⟨(R (R Z1976 u104 104) u118 118),Z5659,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6380,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4688,Z7459,(R Z464 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5346 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5791,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3209 126),Z6668,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z650,(R Z5001 u127 127),(R Z7652 u85 85),Z650⟩,⟨(R u76 Z1430 76),Z5456,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2493 108),Z5974,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3471,Z6847,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,Z7073,(R u1 Z39 1)⟩,⟨Z887,(R (R (R Z5126 u84 84) u96 96) u127 127),Z887,Z887⟩,⟨Z1763,(R Z5600 u96 96),Z1763,Z1763⟩,⟨Z2703,Z6212,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R (R Z7277 u35 35) u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5238 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 Z2047 40),Z5693,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2953 121),Z6446,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4914 u84 84),(R Z7503 u85 85),(R Z514 u12 12)⟩,⟨Z1325,(R Z5389 u127 127),Z1325,Z1325⟩,⟨(R (R Z2318 u46 46) u61 61),Z5819,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6732,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z687,Z5039,Z7732,Z687⟩,⟨(R Z1498 u85 85),Z5488,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2556,Z6024,Z2556,Z2556⟩,⟨Z3524,(R (R Z6894 u35 35) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R (R Z7121 u35 35) u99 99),(R u65 Z71 65)⟩,⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨Z1888,(R Z5618 u96 96),Z1888,Z1888⟩,⟨(R Z2766 u118 118),Z6272,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4448 u96 96),Z7343,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1141 7),Z5288,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z5724 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z583 76),Z4950,(R (R Z7546 u35 35) u99 99),(R u76 Z583 76)⟩,⟨Z1369,Z5415,Z1369,Z1369⟩,⟨(R u126 Z2384 126),(R Z5842 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R (R Z7769 u35 35) u99 99),(R u7 Z716 7)⟩,⟨Z1577,(R Z5510 u96 96),Z1577,Z1577⟩,⟨Z2610,Z6068,Z2610,Z2610⟩,⟨Z3572,Z6946,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,Z7173,(R Z190 u84 84)⟩,⟨Z974,(R Z5180 u84 84),Z974,Z974⟩,⟨Z1922,(R Z5638 u96 96),Z1922,Z1922⟩,⟨Z2849,(R (R Z6322 u35 35) u99 99),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z404 1),Z4536,(R (R Z7416 u35 35) u99 99),(R u1 Z404 1)⟩,⟨Z1206,(R Z5311 u127 127),Z1206,Z1206⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z6596,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z621,Z4977,Z7595,Z621⟩,⟨Z1391,(R Z5432 u96 96),Z1391,Z1391⟩,⟨Z2428,(R Z5862 u127 127),Z2428,Z2428⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩,⟨⟨Z754,(R Z5085 u84 84),Z754,Z754⟩,⟨(R u64 Z1625 64),Z5549,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2661,Z6116,Z2661,Z2661⟩,⟨Z3666,(R Z6976 u85 85),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z6990,(R u1 Z7 1)⟩,⟨Z782,(R Z5091 u84 84),Z782,Z782⟩,⟨(R u65 Z1694 65),Z5559,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6130,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,Z7185,(R u71 (R u65 Z221 65) 71)⟩,⟨Z979,(R Z5185 u84 84),Z979,Z979⟩,⟨Z1931,(R Z5643 u96 96),Z1931,Z1931⟩,⟨Z2863,Z6342,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R Z7433 u85 85),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5321,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u108 Z2216 108),(R Z5767 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u108 Z3105 108),Z6618,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z628,(R Z4982 u96 96),(R (R Z7612 u35 35) u99 99),Z628⟩,⟨Z1396,(R Z5437 u96 96),Z1396,Z1396⟩,⟨Z2449,(R Z5870 u127 127),Z2449,Z2449⟩,⟨Z3430,Z6816,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7039,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z5115 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5587 u96 96),Z1750,Z1750⟩,⟨Z2682,Z6176,Z2682,Z2682⟩⟩,⟨⟨Z294,(R (R Z4188 u84 84) u127 127),Z7246,Z294⟩,⟨Z1032,Z5215,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5671 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6400,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4716,(R (R Z7472 u35 35) u99 99),Z476⟩,⟨Z1282,(R (R Z5351 u96 96) u127 127),Z1282,Z1282⟩,⟨(R u108 Z2282 108),Z5798,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3231,Z6712,Z3231,Z3231⟩⟩,⟨⟨Z657,Z5019,Z7688,Z657⟩,⟨Z1461,Z5467,Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z5988,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R (R Z6856 u35 35) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,Z7085,(R u1 Z44 1)⟩,⟨Z907,(R Z5133 u84 84),Z907,Z907⟩,⟨Z1834,(R Z5606 u96 96),Z1834,Z1834⟩,⟨(R Z2715 u84 84),Z6240,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4392,Z7298,(R u71 Z327 71)⟩,⟨Z1116,(R Z5243 u96 96),Z1116,Z1116⟩,⟨(R u40 Z2056 40),Z5700,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2958 121),(R (R (R Z6466 u35 35) u85 85) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4924 u96 96),Z7522,(R u76 Z522 76)⟩,⟨Z1337,Z5399,Z1337,Z1337⟩,⟨Z2334,(R Z5831 u127 127),Z2334,Z2334⟩,⟨Z3322,(R (R Z6741 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z699,Z5048,Z7740,Z699⟩,⟨(R u126 Z1544 126),Z5494,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6038,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3545,Z6919,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7135,(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z5163 u84 84),Z941,Z941⟩,⟨Z1899,(R Z5625 u96 96),Z1899,Z1899⟩,⟨Z2826,Z6296,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4464 u96 96),Z7359,(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5299,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,Z5733,Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z6538,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4955,(R Z7568 u85 85),(R u76 Z589 76)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨(R u126 Z2393 126),Z5847,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z6783,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z5073 u84 84),(R (R Z7797 u35 35) u99 99),(R u7 Z725 7)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5515 u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R Z2634 u35 35),Z6080,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3594,Z6957,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R (R Z6994 u35 35) u99 99),(R u1 Z16 1)⟩,⟨Z788,(R Z5095 u84 84),Z788,Z788⟩,⟨(R Z1706 u99 99),Z5564,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2670,Z6138,Z2670,Z2670⟩⟩,⟨⟨Z267,(R Z4132 u84 84),Z7200,Z267⟩,⟨Z984,(R (R Z5189 u84 84) u127 127),Z984,Z984⟩,⟨Z1957,(R Z5647 u96 96),Z1957,Z1957⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6356 u85 85),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4662,Z7444,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5339 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u99 99),Z5777,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6642 u35 35) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z635,(R Z4986 u96 96),Z7630,Z635⟩,⟨Z1403,(R Z5441 u96 96),Z1403,Z1403⟩,⟨(R Z2453 u127 127),Z5956,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7055,(R u65 Z32 65)⟩,⟨(R Z859 u85 85),(R (R Z5119 u84 84) u96 96),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1755,(R Z5592 u96 96),Z1755,Z1755⟩,⟨Z2686,(R Z6188 u85 85),Z2686,Z2686⟩⟩,⟨⟨Z298,(R Z4264 u96 96),Z7254,Z298⟩,⟨Z1047,Z5224,Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z5680,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6410,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4731 u127 127),Z7490,(R u76 Z481 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5371,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5806 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6717,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5027,Z7695,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5477,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,(R (R Z6868 u35 35) u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,Z7092,(R u65 Z64 65)⟩,⟨(R Z911 u84 84),(R Z5138 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 Z1859 108),(R Z5610 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2719,Z6252,Z2719,Z2719⟩⟩,⟨⟨Z334,Z4412,(R (R Z7313 u35 35) u99 99),Z334⟩,⟨(R (R Z1126 u85 85) u118 118),Z5261,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R u57 Z2095 57),Z5705,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z6488 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4931,Z7529,(R u76 Z573 76)⟩,⟨Z1341,Z5406,Z1341,Z1341⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨Z3337,(R Z6752 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z703,Z5052,Z7746,Z703⟩,⟨Z1553,(R Z5502 u127 127),Z1553,Z1553⟩,⟨(R (R Z2586 u54 54) u58 58),Z6046,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3550,(R (R Z6925 u35 35) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z7146,Z160⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5172 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1905,(R (R Z5631 u96 96) u127 127),Z1905,Z1905⟩,⟨Z2833,(R Z6304 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),Z4492,(R (R Z7377 u35 35) u99 99),(R u71 Z368 71)⟩,⟨Z1186,Z5304,Z1186,Z1186⟩,⟨(R (R Z2161 u46 46) u58 58),Z5739,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6558,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4963,(R Z7575 u85 85),(R u76 Z593 76)⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨Z2402,(R Z5851 u127 127),Z2402,Z2402⟩,⟨Z3385,Z6791,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5078 u84 84),(R (R Z7820 u35 35) u99 99),(R u71 Z740 71)⟩,⟨Z1611,(R Z5519 u96 96),Z1611,Z1611⟩,⟨Z2643,Z6098,Z2643,Z2643⟩,⟨Z3610,Z6965,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7001,(R u65 Z20 65)⟩,⟨Z799,(R (R Z5101 u84 84) u127 127),Z799,Z799⟩,⟨Z1723,Z5579,Z1723,Z1723⟩,⟨Z2674,Z6158,Z2674,Z2674⟩⟩,⟨⟨Z285,(R Z4146 u84 84),(R (R Z7220 u35 35) u99 99),Z285⟩,⟨Z988,(R Z5195 u96 96),Z988,Z988⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5651 u96 96) u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u40 Z2897 40),Z6370,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z459,(R Z4671 u127 127),Z7453,Z459⟩,⟨(R u121 Z1268 121),(R Z5343 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2274 108),Z5784,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3199 126),(R (R Z6650 u35 35) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z646,(R (R Z4990 u96 96) u127 127),(R Z7643 u85 85),Z646⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u64 (R u40 Z2474 40) 64),Z5964,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3458,(R (R Z6841 u35 35) u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7068,(R u1 Z36 1)⟩,⟨Z879,(R (R Z5123 u84 84) u96 96),Z879,Z879⟩,⟨Z1760,(R (R Z5597 u96 96) u127 127),Z1760,Z1760⟩,⟨Z2697,Z6202,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z316 7),Z4340,Z7263,(R u7 Z316 7)⟩,⟨Z1079,(R Z5235 u96 96),Z1079,Z1079⟩,⟨(R u40 Z2041 40),Z5688,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2950 121),(R (R Z6424 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,(R Z4906 u84 84),Z7498,Z486⟩,⟨Z1316,(R Z5381 u127 127),Z1316,Z1316⟩,⟨Z2295,(R Z5815 u127 127),Z2295,Z2295⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6724 u35 35) u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z683,Z5036,Z7711,Z683⟩,⟨(R Z1495 u85 85),Z5484,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2548 121),(R (R Z6004 u35 35) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z6891,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R (R (R Z7111 u35 35) u85 85) u99 99),(R u65 Z68 65)⟩,⟨Z915,(R Z5146 u84 84),Z915,Z915⟩,⟨Z1871,(R Z5615 u96 96),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z6262,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4441 u96 96),Z7329,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5716 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4936 u127 127),Z7540,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1358,(R Z5411 u127 127),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z5839,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6761,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5060 u84 84) u96 96),(R (R Z7753 u35 35) u99 99),(R u7 Z710 7)⟩,⟨Z1566,(R Z5507 u127 127),Z1566,Z1566⟩,⟨Z2602,(R Z6054 u85 85),Z2602,Z2602⟩,⟨Z3568,Z6937,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3868,(R (R Z7156 u35 35) u99 99),(R Z165 u12 12)⟩,⟨Z971,(R Z5176 u84 84),Z971,Z971⟩,⟨Z1919,(R Z5635 u96 96),Z1919,Z1919⟩,⟨Z2839,Z6314,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),Z4508,(R (R Z7404 u35 35) u99 99),(R u1 Z392 1)⟩,⟨Z1200,Z5308,Z1200,Z1200⟩,⟨(R u108 Z2173 108),Z5745,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3048 121),(R (R Z6576 u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,Z4968,Z7586,Z615⟩,⟨Z1388,Z5429,Z1388,Z1388⟩,⟨Z2413,(R Z5856 u127 127),Z2413,Z2413⟩,⟨Z3412,(R (R Z6799 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R Z5082 u84 84),(R (R Z7831 u35 35) u99 99),(R u71 Z748 71)⟩,⟨(R u64 Z1616 64),Z5534,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2652,Z6110,Z2652,Z2652⟩,⟨Z3656,(R Z6973 u85 85),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7014,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5583 u127 127),Z1739,Z1739⟩,⟨Z2678,Z6168,Z2678,Z2678⟩⟩,⟨⟨Z289,(R Z4172 u84 84),(R Z7235 u85 85),Z289⟩,⟨Z995,Z5206,Z995,Z995⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R (R Z2926 u118 118) u128 128),Z6390,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4696,(R (R Z7461 u35 35) u99 99),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z5347 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5794,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6672,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z651,Z5008,(R Z7665 u85 85),Z651⟩,⟨(R u76 Z1436 76),Z5457,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5976,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3472,(R (R Z6849 u35 35) u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R (R Z7075 u35 35) u99 99),(R u1 Z40 1)⟩,⟨Z888,(R Z5127 u84 84),Z888,Z888⟩,⟨Z1764,(R Z5601 u96 96),Z1764,Z1764⟩,⟨Z2704,Z6224,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z320 71),(R Z4372 u96 96),Z7290,(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5239 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 Z2052 40),Z5694,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4915 u84 84),(R Z7504 u85 85),(R Z515 u12 12)⟩,⟨Z1326,Z5395,Z1326,Z1326⟩,⟨(R (R Z2320 u46 46) u61 61),Z5821,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z5041 u127 127),Z7733,Z689⟩,⟨(R Z1499 u85 85),Z5489,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2560,Z6028,Z2560,Z2560⟩,⟨Z3527,Z6895,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7126,Z88⟩,⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨Z1893,(R Z5619 u96 96),Z1893,Z1893⟩,⟨(R (R Z2767 u85 85) u118 118),Z6284,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4452 u96 96),(R (R Z7346 u35 35) u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5728,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z6524,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4951 u127 127),(R (R Z7549 u35 35) u99 99),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1372,(R Z5416 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z5843,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R (R Z6772 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R Z5068 u84 84),Z7774,(R u7 Z719 7)⟩,⟨Z1578,(R Z5511 u96 96),Z1578,Z1578⟩,⟨(R Z2611 u118 118),Z6070,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3574,Z6949,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3915,Z7174,(R u7 (R u1 Z195 1) 7)⟩,⟨Z975,(R Z5181 u84 84),Z975,Z975⟩,⟨Z1923,(R Z5639 u96 96),Z1923,Z1923⟩,⟨Z2850,(R (R Z6324 u35 35) u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z405 1),Z4548,Z7421,(R u1 Z405 1)⟩,⟨Z1207,(R Z5312 u127 127),Z1207,Z1207⟩,⟨Z2208,(R Z5751 u127 127),Z2208,Z2208⟩,⟨(R Z3069 u127 127),Z6600,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z623,(R Z4978 u127 127),(R (R Z7598 u35 35) u99 99),Z623⟩,⟨Z1392,(R Z5433 u96 96),Z1392,Z1392⟩,⟨Z2429,Z5864,Z2429,Z2429⟩,⟨Z3424,Z6808,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z5086 u84 84),Z758,Z758⟩,⟨(R u64 Z1626 64),(R Z5550 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2662 u99 99),Z6118,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3668,(R Z6981 u85 85),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37380 ok37380)
