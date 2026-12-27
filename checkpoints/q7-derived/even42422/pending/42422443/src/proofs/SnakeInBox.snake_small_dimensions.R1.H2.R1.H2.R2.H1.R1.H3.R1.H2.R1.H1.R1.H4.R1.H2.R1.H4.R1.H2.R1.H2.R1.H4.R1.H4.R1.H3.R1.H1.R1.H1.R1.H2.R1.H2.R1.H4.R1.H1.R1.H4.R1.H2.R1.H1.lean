import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s26160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 8855148809891132719132) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 14764703795) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 990900782826750022) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 1026915284316078212) (lf 8264898036627138740254) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 98531217785703672605851654) (lf 8117504215927661133832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194289)) (node (node (lf 1220629) (lf 900827139132686376) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410598) (lf 1144046258291196016) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13893165199) (lf 5682263785514463297550) (lf 13893165199) (lf 13893165199)) (lf 16980599003)) (node (node (lf 10404369013426366930962) (lf 1026930679290298440) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023575) (lf 1112519959240359948) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 7305631313796454940698) (lf 1794139) (lf 1794139)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 1026915283510263836) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 882783601417109512) (lf 8523341855) (lf 8523341855)) (node (lf 16175128777) (lf 130856648556636) (lf 16175128777) (lf 16175128777))) (node (node (lf 11610988677) (lf 1026927927625547800) (lf 11610988677) (lf 11610988677)) (node (lf 8486285992611741450374) (lf 900814494748966952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 5903624713299868942348) (lf 114912455614601) (lf 114912455614601)) (lf 2023669)) (node (node (lf 117108525703317) (lf 125355869429860) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460911) (lf 9298239993616737894484) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 882808890587578382) (lf 6107603027) (lf 6107603027)) (lf 139105067049149)) (node (node (lf 33537051025421) (lf 1080989267981631588) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 936833392875012122) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 108861986488346) (lf 68725987057749) (lf 68725987057749)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954585) (lf 9297969746852769595420) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806208975238779568176) (lf 6936669400828223897608) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 200119438671972)) (node (node (lf 11879440525) (lf 837755301926486044) (lf 11879440525) (lf 11879440525)) (node (lf 12416524425) (lf 963865989312331822) (lf 12416524425) (lf 12416524425)) (node (lf 1695949) (lf 6493974566855176880140) (lf 1695949) (lf 1695949)) (lf 8121131061)) (node (node (lf 10268893331) (lf 107214061633582) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 107761266745352) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 5903651739295679725588) (lf 14295916693) (lf 14295916693)) (lf 17114833121)) (node (node (lf 103914654638235) (lf 7084252369413516525592) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 12013928496) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 13154648096) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 811043) (lf 8265096193911231774748) (lf 811043) (lf 811043)) (node (lf 1597507) (lf 8117360100739585015816) (lf 1597507) (lf 1597507)) (lf 140203773485287)) (node (node (lf 14027202697) (lf 1135014318951071772) (lf 14027202697) (lf 14027202697)) (node (lf 61026184060943) (lf 963875884916981824) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832771277) (lf 103363488743436) (lf 14832771277) (lf 14832771277)) (lf 974951)) (node (node (lf 10268893321) (lf 1080971125435793466) (lf 10268893321) (lf 10268893321)) (node (lf 516135) (lf 1112477078286237708) (lf 516135) (lf 516135)) (node (lf 14430036119) (lf 103364025614356) (lf 14430036119) (lf 14430036119)) (lf 3318163)) (node (node (lf 121508719730837) (lf 1135001674298916888) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 120959433367644) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843361) (lf 108863462883376) (lf 1843361) (lf 1843361)) (lf 3473719)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 6862945485923151052828) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 5239505895649074839560) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400238163494748198) (lf 13960249424) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 1368103) (lf 1080958479173025822) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 8781641045777941495816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974481)) (node (node (lf 83417800140907063963435012) (lf 1080971124227833896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8855446057362144362542) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 8117234003248553295886) (lf 62128917192783) (lf 62128917192783)) (lf 17114816699)) (node (node (lf 8043492070650799079562) (lf 1135017070347386952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 12013649934) (lf 3825639465) (lf 3825639465)) (node (lf 6107586587) (lf 8781370839695903424538) (lf 6107586587) (lf 6107586587)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 1135001674567352348) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 8781289765007005958152) (lf 17114341567) (lf 17114341567)) (lf 16175112361)) (node (node (lf 112711552966797) (lf 107212585238552) (lf 112711552966797) (lf 112711552966797)) (node (lf 1333091880732508168) (lf 1135001675372658728) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027399365) (lf 7674512144379207122956) (lf 14027399365) (lf 14027399365)) (lf 2007219)) (node (node (lf 117110136348821) (lf 131954482970736) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686313) (lf 1080987063925211232) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 936856484162699278) (lf 14295916691) (lf 14295916691)) (lf 1139548161054572732)) (node (node (lf 33537319477269) (lf 1135032463510175844) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 1112492472791433248) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 130852219371546) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 10805813401) (lf 8855274910680699322396) (lf 10805813401) (lf 10805813401)) (node (lf 106115691323553) (lf 84671522357256) (lf 106115691323553) (lf 106115691323553)) (lf 200119438671972)) (node (node (lf 14026924169) (lf 900827138327379996) (lf 14026924169) (lf 14026924169)) (node (lf 12685025453) (lf 1135002775152721966) (lf 12685025453) (lf 12685025453)) (node (lf 1679499) (lf 8117288045344570212364) (lf 1679499) (lf 1679499)) (lf 7852564565)) (node (node (lf 14429642899) (lf 954870335466537012) (lf 14429642899) (lf 14429642899)) (node (lf 11363716799950966136882) (lf 891787497708085256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482325) (lf 8781343814799604269076) (lf 16443482325) (lf 16443482325)) (lf 17114603713)) (node (node (lf 121506572230805) (lf 774706007527112728) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 990895284127760444) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 108862389141536) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 15369314467) (lf 9371900838335818137628) (lf 15369314467) (lf 15369314467)) (node (lf 1614019) (lf 7305757404690416893960) (lf 1614019) (lf 1614019)) (lf 8855513644349823500462)) (node (node (lf 936845489046913160) (lf 900806796221415454) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 7449600047) (lf 105564659974208) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 990899679557025804) (lf 14832738445) (lf 14832738445)) (lf 2023639)) (node (node (lf 12416393365) (lf 900827140743299136) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1112485874379390988) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 13154549780) (lf 14430150809) (lf 14430150809)) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 8855247886883911794712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 130855038509166) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 120958090969136) (lf 15504023779) (lf 15504023779)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 855771900802187414) (lf 8855193845887406506012) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592315) (lf 6936606350433440595976) (lf 4362592315) (lf 4362592315)) (node (lf 16040911015) (lf 15973515374) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171595) (lf 3383707) (lf 1171595) (lf 1171595)) (node (lf 6912598055) (lf 8855247890182446678046) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 6493893502061884063756) (lf 1646665) (lf 1646665)) (lf 1007733)) (node (node (lf 83418980840616371454885892) (lf 95669055479854) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446953) (lf 1035926878395613236) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 8117261024846317568014) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615709)) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 107764153221140) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 96767358402586) (lf 16846135515) (lf 16846135515)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884652056) (lf 7379481341585722294300) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 6936642379230459625480) (lf 12819226783) (lf 12819226783)) (lf 131956832239784)) (node (node (lf 1216014783430647814) (lf 756690508633669660) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879653543) (lf 7084360464600666636328) (lf 11879653543) (lf 11879653543)) (node (lf 13490495625) (lf 5903651734897633214476) (lf 13490495625) (lf 13490495625)) (lf 2056371)) (node (node (lf 7822230218758660702340) (lf 878300895061114926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174817457) (lf 806221308240166920) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 7674737325460087685134) (lf 1744981) (lf 1744981)) (lf 1720444884832141374)) (node (node (lf 51131384602653) (lf 1135033563021803622) (lf 51131384602653) (lf 51131384602653)) (node (lf 105016045559963) (lf 135802840678432) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 96767761055776) (lf 123709890978005) (lf 123709890978005)) (lf 3408169))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 15100813469) (lf 7822284264148849655836) (lf 15100813469) (lf 15100813469)) (node (lf 12953559225) (lf 7305631303900850290696) (lf 12953559225) (lf 12953559225)) (lf 69826572574767)) (node (node (lf 10805682313) (lf 1008892087766876188) (lf 10805682313) (lf 10805682313)) (node (lf 103365905588364) (lf 1135006073687605300) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695883) (lf 882802293383495692) (lf 1695883) (lf 1695883)) (lf 16980549845)) (node (node (lf 1253401) (lf 1080971125033140276) (lf 1253401) (lf 1253401)) (node (lf 12685090997) (lf 936823497270362120) (lf 12685090997) (lf 12685090997)) (node (lf 16443416725) (lf 7674566191972782178324) (lf 16443416725) (lf 16443416725)) (lf 16175079617)) (node (node (lf 88521223348365) (lf 8855148807692109463576) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311901) (lf 108864805060659) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305041) (lf 130852622024736) (lf 15101305041) (lf 15101305041)) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611218053) (lf 1026906485001322524) (lf 11611218053) (lf 11611218053)) (node (lf 8412670172896167502018) (lf 936856483760046088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974385)) (node (node (lf 1204243) (lf 1080950781316562974) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 1035944474071318612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 8117459182130410602508) (lf 5436465167) (lf 5436465167)) (lf 2056315)) (node (node (lf 6789122479188201341064) (lf 1035935129564659776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 135802840514572) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 8117504222524730900500) (lf 15101239449) (lf 15101239449)) (lf 3326217)) (node (node (lf 1302559) (lf 8855446045267516456984) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 990900781685899334) (lf 106115557138589) (lf 106115557138589)) (node (lf 195720855199842) (lf 13154877500) (lf 195720855199842) (lf 195720855199842)) (lf 3277117)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 783720903631814684) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 8781280757807751200776) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 130855172161606) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 17985282052) (lf 107213927677976) (lf 17985282052) (lf 17985282052)) (node (lf 11745419427) (lf 1008893186003435550) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 8117206980551277395980) (lf 13490512069) (lf 13490512069)) (lf 1007699)) (node (node (lf 117108257235091) (lf 107215270019136) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155863667154984) (lf 9298239982621621616704) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16174948553) (lf 87970459942926) (lf 16174948553) (lf 16174948553)) (lf 8389369917)) (node (node (lf 51129505521691) (lf 1135030264486920288) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 12013699092) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 990899680496549914) (lf 1810525) (lf 1810525)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910173) (lf 783712105122873372) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356260913) (lf 81372987424776) (lf 35738356260913) (lf 35738356260913)) (lf 131956697792680)) (node (node (lf 11745353871) (lf 107213927710748) (lf 11745353871) (lf 11745353871)) (node (lf 1515689) (lf 810743601981456430) (lf 1515689) (lf 1515689)) (node (lf 1646729) (lf 7305604284502109274124) (lf 1646729) (lf 1646729)) (lf 2007157)) (node (node (lf 2080579607) (lf 954870335063883822) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 806229004821676040) (lf 417827) (lf 417827)) (node (lf 1531287650685304852) (lf 8117504219226196017166) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 17114718399)) (node (node (lf 51131384569869) (lf 1144046259834699888) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 16577200160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 103364830920736) (lf 139103322218653) (lf 139103322218653)) (lf 3162411))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 15101075617) (lf 864776898415689756) (lf 15101075617) (lf 15101075617)) (node (lf 12953526449) (lf 8781370829800298774536) (lf 12953526449) (lf 12953526449)) (lf 13503521126143398363182)) (node (node (lf 14027071629) (lf 1035935127148740636) (lf 14027071629) (lf 14027071629)) (node (lf 3288719375) (lf 102266125090874) (lf 3288719375) (lf 3288719375)) (node (lf 1794187) (lf 8781442889593360089100) (lf 1794187) (lf 1794187)) (lf 16443416757)) (node (node (lf 10330428896601853558792) (lf 878307492936286266) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058197) (lf 12013600776) (lf 12685058197) (lf 12685058197)) (node (lf 9003002017000365523092) (lf 882802293920366612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139654084690112)) (node (node (lf 121506840682637) (lf 8855193843688383250456) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696767516) (lf 114362364092496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123709890896033) (lf 936856486444400688) (lf 123709890896033) (lf 123709890896033)) (lf 3522869))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369412781) (lf 9372026939125384740892) (lf 15369412781) (lf 15369412781)) (node (lf 8412670172895966150788) (lf 7674737322161552801800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7583965233)) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 1080981569856733270) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (lf 8523833435)) (node (node (lf 50031738724379) (lf 1144021520621748288) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564823) (lf 9395658764) (lf 1564823) (lf 1564823)) (node (lf 123159665344664) (lf 130851816718356) (lf 123159665344664) (lf 123159665344664)) (lf 3260685)) (node (node (lf 10551816850933027127318) (lf 774706007795548188) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139101174472861) (lf 13960110160) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 114361826410556) (lf 16443547845) (lf 16443547845)) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 105014166282395) (lf 9297870667660967264284) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 14765416540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808365639) (lf 13289160774) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 1026919682362589316) (lf 783720903766032414) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 98531217821735768159698950) (lf 114358336749576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175194321)) (node (node (lf 29139004497941) (lf 954870334661230632) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071953480082833550) (lf 139649520484472) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 6936642382528994508814) (lf 16040714383) (lf 16040714383)) (lf 16980598971)) (node (node (lf 102815008792731) (lf 1035937878545055816) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 846775145766289422) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 7674566195271317061658) (lf 6241869907) (lf 6241869907)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 1035922482765021212) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 7305550239107557474312) (lf 12953575611) (lf 12953575611)) (lf 16175128745)) (node (node (lf 11611119757) (lf 1035935126880305176) (lf 11611119757) (lf 11611119757)) (node (lf 1384489) (lf 954857690277511208) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 6493920523659648335884) (lf 1646791) (lf 1646791)) (lf 2056437)) (node (node (lf 99516071190661) (lf 125357413204068) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 9372026969911710318676) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 8117414147233648443406) (lf 6107619411) (lf 6107619411)) (lf 16980549853)) (node (node (lf 51129237069837) (lf 125353654681700) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 990890334647713818) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 8117504225823265783834) (lf 53332555767837) (lf 53332555767837)) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 12953329823) (lf 7084387479601361141788) (lf 12953329823) (lf 12953329823)) (node (lf 11806208975238779568160) (lf 882790198486974472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 24428544100)) (node (node (lf 14026924173) (lf 878304192388087836) (lf 14026924173) (lf 14026924173)) (node (lf 19998818338) (lf 1008901985586118702) (lf 19998818338) (lf 19998818338)) (node (lf 1679555) (lf 6936696424625011425292) (lf 1679555) (lf 1679555)) (lf 8389566565)) (node (node (lf 10671562903) (lf 878304193998700596) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 107764153122824) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 6493947549655459119124) (lf 121510330785989) (lf 121510330785989)) (lf 17114833089)) (node (node (lf 121506840682651) (lf 8264843990133075312664) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 16577331248) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 1071964474192019488) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 8412670146501176623132) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (lf 140203773452463)) (node (node (lf 14027202721) (lf 94568604327966) (lf 14027202721) (lf 14027202721)) (node (lf 3154436111) (lf 1008911881190768704) (lf 3154436111) (lf 3154436111)) (node (lf 14027432077) (lf 8781496932788888633356) (lf 14027432077) (lf 14027432077)) (lf 974935)) (node (node (lf 88520954912905) (lf 107214866939962) (lf 88520954912905) (lf 88520954912905)) (node (lf 319511) (lf 792710503654096908) (lf 319511) (lf 319511)) (node (lf 1108003719927611542) (lf 891820488291565588) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795)) (node (node (lf 121508719730829) (lf 6641611576436974796824) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1605811) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 8781541988576371720240) (lf 6913040483) (lf 6913040483)) (lf 3522871)))) (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 105014032031887) (lf 7084306414808068325404) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 5682227753418909384712) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040911075) (lf 1071971073677705296) (lf 16040911075) (lf 16040911075))) (node (node (lf 13490266249) (lf 3441021) (lf 13490266249) (lf 13490266249)) (node (lf 3154452519) (lf 783713204634501150) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 130851011411976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974449)) (node (node (lf 83418980732527781374738436) (lf 107213658980392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 1008901982096457774) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 81373390077966) (lf 62128917192777) (lf 62128917192777)) (lf 16846250171)) (node (node (lf 8043618172539944263818) (lf 1144024269602144328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 16577052686) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 6936768489915630878746) (lf 8255135771) (lf 8255135771)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 1144008873822109724) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 5682263782215928414216) (lf 12819325103) (lf 12819325103)) (lf 15369576617)) (node (node (lf 7527046286980775231620) (lf 1134990677303123992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1333096278779019272) (lf 1144008874627416104) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14027399365) (lf 8117234002149041668108) (lf 14027399365) (lf 14027399365)) (lf 2056439)) (node (node (lf 6641530511650192507012) (lf 13087637624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 1135033558257041510) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 990899679691243534) (lf 14698602707) (lf 14698602707)) (lf 2089087)) (node (node (lf 51129505521685) (lf 1144039659006836836) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228358203) (lf 107762877358112) (lf 4228358203) (lf 4228358203)) (node (lf 12839492374438441861148) (lf 6936768493214165762080) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893785) (lf 837755300651417628) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575601) (lf 6493974564656153624584) (lf 12953575601) (lf 12953575601)) (lf 1957999)) (node (node (lf 11879587983) (lf 954848892238331932) (lf 11879587983) (lf 11879587983)) (node (lf 11879686285) (lf 837768498280611892) (lf 11879686285) (lf 11879686285)) (node (lf 1695939) (lf 87970325725196) (lf 1695939) (lf 1695939)) (lf 7852564533)) (node (node (lf 14429708439) (lf 1026919680415924276) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 891811141637423112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 6493974571253223391252) (lf 14832803989) (lf 14832803989)) (lf 16980517089)) (node (node (lf 103914386186381) (lf 6641539518842936737816) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 1112510066856788028) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 8117504229121800667168) (lf 53332555735073) (lf 53332555735073)) (lf 3309873))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 12148121763) (lf 8855446047466539712540) (lf 12148121763) (lf 12148121763)) (node (lf 1630403) (lf 8117414143935113560072) (lf 1630403) (lf 1630403)) (lf 9372026984762365821102)) (node (node (lf 936845490254889100) (lf 900827138461597726) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 7449468943) (lf 1135012670757371968) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 13154484236) (lf 1695823) (lf 1695823)) (lf 206716307161204)) (node (node (lf 10805780617) (lf 954870336271843392) (lf 10805780617) (lf 10805780617)) (node (lf 1515687) (lf 1112492471449255948) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 1071964473386713108) (lf 15101255833) (lf 15101255833)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 810731503863889944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021037) (lf 135805659545710) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 130853695766576) (lf 15772459235) (lf 15772459235)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 855771900802187406) (lf 756690507358601244) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362592303) (lf 882782501905465352) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 11342766243) (lf 7084387480700872769566) (lf 11342766243) (lf 11342766243)) (node (lf 44535120453641) (lf 6936615359831718608908) (lf 44535120453641) (lf 44535120453641)) (lf 958563)) (node (node (lf 83418980840616371656237060) (lf 107214062059566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369129474381430824) (lf 8855392020763685584954) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513271053890756680) (lf 84671925010446) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615677)) (node (node (lf 18143888236565) (lf 1026943869671735392) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 135802840580116) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 882808891392884762) (lf 14832853147) (lf 14832853147)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225564) (lf 7822203199355556839452) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 882786899952041992) (lf 17114325167) (lf 17114325167)) (lf 1080990369708572840)) (node (node (lf 1216014783430770703) (lf 878294296783290396) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11342766217) (lf 9298113868637915480104) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 6493947545257412608012) (lf 13490495625) (lf 13490495625)) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 878304193596047406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320616) (lf 806222407751811080) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531287651155091538) (lf 8117459183229922230286) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1720444884563640382)) (node (node (lf 33537050976269) (lf 1144040762276560998) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 1112510064977739808) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 8781442900588476366880) (lf 121510733455517) (lf 121510733455517)) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (node (lf 12953329817) (lf 7896071240443822080028) (lf 12953329817) (lf 12953329817)) (node (lf 106115557105825) (lf 7674566185375712411656) (lf 106115557105825) (lf 106115557105825)) (lf 69826438291503)) (node (node (lf 11879424137) (lf 1008913529384468508) (lf 11879424137) (lf 11879424137)) (node (lf 1433647) (lf 864793394579767354) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 7305703363693911605260) (lf 1794243) (lf 1794243)) (lf 16980549813)) (node (node (lf 18143619768329) (lf 107214464286772) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447573) (lf 990890333439754248) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 8117288049742616723476) (lf 134705007206597) (lf 134705007206597)) (lf 139654890127584)) (node (node (lf 103914654638229) (lf 711652312061558808) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 108864805953606) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843421) (lf 8117414165925346115632) (lf 1843421) (lf 1843421)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 15369347241) (lf 9298185919634883772444) (lf 15369347241) (lf 15369347241)) (node (lf 7822338331541218279556) (lf 990899679288590344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584211025)) (node (node (lf 1812111379) (lf 1080971123556745246) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 1080980470345105492) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (lf 8523849851)) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 891811141905858572) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 114359142055956) (lf 14295834777) (lf 14295834777)) (lf 3178765)) (node (node (lf 18144022454287) (lf 1008889887468552216) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 13289021510) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 1071964476071067708) (lf 15369789637) (lf 15369789637)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 18144022470681) (lf 837764099160358940) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 5460875831733246869512) (lf 4228341791) (lf 4228341791)) (node (lf 16175128805) (lf 120960238452816) (lf 16175128805) (lf 16175128805))) (node (node (lf 17985404941) (lf 878300893584719896) (lf 17985404941) (lf 17985404941)) (node (lf 15503515811) (lf 783720904437121064) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (lf 1007667)) (node (node (lf 99516339626131) (lf 109964250415176) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 8855392028460266979400) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 882802293517713422) (lf 16175079633) (lf 16175079633)) (lf 14020088513050675216444)) (node (node (lf 15944730714125) (lf 1035953267949748324) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 846775146571595802) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 13154598938) (lf 68725987057755) (lf 68725987057755)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 9297942725255005323292) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8781316786604770230280) (lf 35738356162593) (lf 35738356162593)) (lf 16040943843)) (node (node (lf 7600842271574514024582) (lf 783712106397941788) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1384585) (lf 864786797510000686) (lf 1384585) (lf 1384585)) (node (lf 745551) (lf 8117261023746805940236) (lf 745551) (lf 745551)) (lf 8389599349)) (node (node (lf 5838675991) (lf 1026916381881040942) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 806241099449761800) (lf 417811) (lf 417811)) (node (lf 1531287651155091476) (lf 114358739402766) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 140204578824383)) (node (node (lf 85837127663781805736280084) (lf 138551552344184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126003273486450842) (lf 107764153450544) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 891820489096871968) (lf 139103053717661) (lf 139103053717661)) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 8265006124671624773784) (lf 9298023790048298139676) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953526433) (lf 882802293115060232) (lf 12953526433) (lf 12953526433)) (lf 13503584177088541343790)) (node (node (lf 14027202701) (lf 1080971123422527516) (lf 14027202701) (lf 14027202701)) (node (lf 7449485359) (lf 1135009372222488634) (lf 7449485359) (lf 7449485359)) (node (lf 1925259) (lf 882808890453360652) (lf 1925259) (lf 1925259)) (lf 1135041811574325428)) (node (node (lf 88520954929301) (lf 900827140340645946) (lf 88520954929301) (lf 88520954929301)) (node (lf 16443220149) (lf 9127780360) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 8117360107336654782484) (lf 1761367) (lf 1761367)) (lf 138554573062336)) (node (node (lf 121508719763613) (lf 783720903363379224) (lf 121508719763613) (lf 121508719763613)) (node (lf 11658900736126696718364) (lf 135803646279760) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101304993) (lf 990899681972944944) (lf 15101304993) (lf 15101304993)) (lf 3359031))) (node (node (node (lf 9740205152082650513412) (lf 3473785) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15369412741) (lf 1134992876326813724) (lf 15369412741) (lf 15369412741)) (node (lf 1630279) (lf 8117459179931387346952) (lf 1630279) (lf 1630279)) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 878300894658461736) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 1080987067414872160) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 120955675049996) (lf 16040730831) (lf 16040730831)) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 954873085252239432) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023615) (lf 12013633548) (lf 2023615) (lf 2023615)) (node (lf 117661972889752) (lf 6493974574551758274586) (lf 117661972889752) (lf 117661972889752)) (lf 3293453)) (node (node (lf 10551816850933027094542) (lf 6862900449926877265948) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 103915996946589) (lf 13959618640) (lf 103915996946589) (lf 103915996946589)) (node (lf 2007269) (lf 120958896275516) (lf 2007269) (lf 2007269)) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3375433) (lf 286725) (lf 286725)) (node (lf 88521357582479) (lf 774711505353768988) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 15973376110) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808136231) (lf 1071965576119566406) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490004101) (lf 3375485) (lf 13490004101) (lf 13490004101)) (node (lf 1026919682631024772) (lf 837764099294576670) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 127008023060679) (lf 8781587002582412951560) (lf 127008023060679) (lf 127008023060679)) (lf 16175194289)) (node (node (lf 46732801155093) (lf 1026913083346157608) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410574) (lf 1144052855360962684) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 882786900354695182) (lf 1712209) (lf 1712209)) (lf 17114816747)) (node (node (lf 102815008776339) (lf 1080973874818842696) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 107764153171982) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 8117288053041151606810) (lf 8255152219) (lf 8255152219)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 1080958479038808092) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 8117206978352254140424) (lf 12953575599) (lf 12953575599)) (lf 15503794345)) (node (node (lf 13758603405) (lf 1080947480969371672) (lf 13758603405) (lf 13758603405)) (node (lf 26940786663433) (lf 963864889532268584) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 882786900220477452) (lf 13490512009) (lf 13490512009)) (lf 2007267)) (node (node (lf 117108257235077) (lf 126456924831846) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686383) (lf 1135023662652391508) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 103363622961166) (lf 14430150867) (lf 14430150867)) (lf 16980549821)) (node (node (lf 51131384569883) (lf 125357412778084) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 12013748250) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 114359544709146) (lf 68725987057693) (lf 68725987057693)) (lf 3440927))) (node (node (node (lf 1155205) (lf 3506533) (lf 1155205) (lf 1155205)) (node (lf 15100813471) (lf 8264979100320919928860) (lf 15100813471) (lf 15100813471)) (node (lf 11806208975238511067168) (lf 7674539163777948139528) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 24428642416)) (node (node (lf 10805698697) (lf 878307490923020316) (lf 10805698697) (lf 10805698697)) (node (lf 19998916654) (lf 1080959579624177710) (lf 19998916654) (lf 19998916654)) (node (lf 1794253) (lf 882793497290342412) (lf 1794253) (lf 1794253)) (lf 8389566549)) (node (node (lf 14429659287) (lf 878307492533633076) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 107761267302408) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 882790199292280852) (lf 121510330785941) (lf 121510330785941)) (lf 17114734817)) (node (node (lf 86322065875085) (lf 9297861658262689251352) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 135802840907836) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 7674737335355692335136) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 1859747) (lf 8855392004271011168284) (lf 1859747) (lf 1859747)) (node (lf 680003) (lf 8781442887394336833544) (lf 680003) (lf 680003)) (lf 9372026984762366017742)) (node (node (lf 792721504878035080) (lf 107213927727134) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 7449468967) (lf 1035933478955040832) (lf 7449468967) (lf 7449468967)) (node (lf 14832738501) (lf 891820487754694668) (lf 14832738501) (lf 14832738501)) (lf 2089207)) (node (node (lf 10805780629) (lf 1135014320964337722) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123072213014) (lf 806241099718197260) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 936856484565352468) (lf 15101255893) (lf 15101255893)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 783709906099617816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665325) (lf 2023620) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913024035) (lf 8117504237917893689392) (lf 6913024035) (lf 6913024035)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3260747) (lf 548871) (lf 548871)) (node (lf 7010483411371519295630) (lf 7822176177757792567324) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808193998979228) (lf 5903588682303826657288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007367) (lf 14765555804) (lf 15504007367) (lf 15504007367))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6912548903) (lf 7084360459103108497438) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 5460875833932270125068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16174948529)) (node (node (lf 83418980840616371656237074) (lf 1135014319756378152) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695688745) (lf 1135002771931463726) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791076936) (lf 882790198889627662) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9372081034554964132026)) (node (node (lf 8043618171440365453450) (lf 1080980471888609364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 1071955127135223822) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388745191374874) (lf 882802294323019802) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 6641611578635998052380) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 5903624711100845686792) (lf 12819325087) (lf 12819325087)) (lf 16174882985)) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 10920724719606218145800) (lf 8264925063722461151272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455598217) (lf 81373255860236) (lf 114912455598217) (lf 114912455598217)) (lf 2056419)) (node (node (lf 7822122132367603810436) (lf 138551552737404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686381) (lf 1135039055815180400) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 13154500622) (lf 14430134419) (lf 14430134419)) (lf 1720444884832141422)) (node (node (lf 33537319477261) (lf 1080990367493259366) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124059) (lf 107764153319456) (lf 4094124059) (lf 4094124059)) (node (lf 12839492372788973043740) (lf 882802294725672992) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326241))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 123705863938201) (lf 9297996768450533867548) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575585) (lf 6936696422425988169736) (lf 12953575585) (lf 12953575585)) (lf 69826572574823)) (node (node (lf 14027071631) (lf 954870333855924252) (lf 14027071631) (lf 14027071631)) (node (lf 103915728511117) (lf 864790096044884020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 8781370831999322030092) (lf 1794255) (lf 1794255)) (lf 7852433461)) (node (node (lf 14429642887) (lf 1026927929504596020) (lf 14429642887) (lf 14429642887)) (node (lf 11363716797751741530132) (lf 891787500996575240) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443416773) (lf 882793497827213332) (lf 16443416773) (lf 16443416773)) (lf 16980517057)) (node (node (lf 121506572230797) (lf 7084261376612771282968) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 12617932860) (lf 35738221977629) (lf 35738221977629)) (node (lf 193520556802128) (lf 114359947362336) (lf 193520556802128) (lf 193520556802128)) (lf 3326257))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (node (lf 15369412771) (lf 1008892086491807772) (lf 15369412771) (lf 15369412771)) (node (lf 1728707) (lf 103363220307976) (lf 1728707) (lf 1728707)) (lf 9372026984762097385646)) (node (node (lf 936845490254889096) (lf 1026907585788018718) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 61026049777679) (lf 1144019870012129344) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 1071964472849842188) (lf 5436465223) (lf 5436465223)) (lf 1693419988264583224)) (node (node (lf 12416458905) (lf 963877535526600768) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 107761535180812) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 7674737328758622568468) (lf 14430052505) (lf 14430052505)) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 8265006119719660945432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 936857586157355078) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 891820490975920188) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178813)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 855771900802154638) (lf 9297915703657241051164) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592287) (lf 8117197971152999383048) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 120959567364166) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 8265006123018195828766) (lf 11745435815) (lf 11745435815)) (node (lf 180324806475784) (lf 882783601685544972) (lf 180324806475784) (lf 180324806475784)) (lf 958547)) (node (node (lf 86321931657363) (lf 107214464712756) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369155862660497448) (lf 9298113878533520130106) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027432137) (lf 6493974567954688507918) (lf 14027432137) (lf 14027432137)) (lf 8389566557)) (node (node (lf 18143888236557) (lf 1035951072684589152) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 891811142442729492) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 8117414153830718210074) (lf 14698569883) (lf 14698569883)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10625756967207516209176) (lf 8264925057125391384604) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 7305577260705321746440) (lf 17114325151) (lf 17114325151)) (lf 126459139653800)) (node (node (lf 10671480967) (lf 94568470110236) (lf 10671480967) (lf 10671480967)) (node (lf 11879653513) (lf 8855446054063609479208) (lf 11879653513) (lf 11879653513)) (node (lf 1712329) (lf 6936669403027247153164) (lf 1712329) (lf 1712329)) (lf 1728691)) (node (node (lf 7822230220957885309060) (lf 878307492130979886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 806225706286743560) (lf 434227) (lf 434227)) (node (lf 1531274456545771540) (lf 108861181181966) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 17114816751)) (node (node (lf 51129237020685) (lf 131954482544752) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221082) (lf 10737836064) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928845) (lf 882808891795537952) (lf 123709890928845) (lf 123709890928845)) (lf 3457321))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 15100813465) (lf 8265006121918684200988) (lf 15100813465) (lf 15100813465)) (node (lf 12953559217) (lf 8117288043145546956808) (lf 12953559217) (lf 12953559217)) (lf 13503584177088541540430)) (node (node (lf 14026907785) (lf 1026906486276390940) (lf 14026907785) (lf 14026907785)) (node (lf 3288719399) (lf 954865387127341114) (lf 3288719399) (lf 3288719399)) (node (lf 1925315) (lf 8117360102938608271372) (lf 1925315) (lf 1925315)) (lf 16443547861)) (node (node (lf 18143619751945) (lf 1135014320561684532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622741) (lf 1112510063367127048) (lf 12416622741) (lf 12416622741)) (node (lf 121510330671253) (lf 87970862596116) (lf 121510330671253) (lf 121510330671253)) (lf 139654890127552)) (node (node (lf 121506840682645) (lf 774711505085333528) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658630518499585720348) (lf 108864805462086) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101304993) (lf 103365904662576) (lf 15101304993) (lf 15101304993)) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 15369412777) (lf 1080949680529866780) (lf 15369412777) (lf 15369412777)) (node (lf 8412634141899923931268) (lf 13154451464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584210993)) (node (node (lf 10134659219) (lf 94569275416616) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 116559776251988) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 8781541968785162420236) (lf 5302181903) (lf 5302181903)) (lf 8389615707)) (node (node (lf 32437673631771) (lf 107215269593152) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 990890333708189708) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 120956211920916) (lf 15101141145) (lf 15101141145)) (lf 3195149)) (node (node (lf 18144022421519) (lf 1080947481506611224) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557073053) (lf 16577511494) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876195) (lf 7674737350748855124028) (lf 1876195) (lf 1876195)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 35736342749213) (lf 864785696924631068) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 5903597689503081414664) (lf 8523341883) (lf 8523341883)) (node (lf 15504023753) (lf 8781641085360360095824) (lf 15504023753) (lf 15504023753))) (node (node (lf 147336437276676) (lf 900827138058944536) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503581351) (lf 837764099965665320) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 8781289767206029213708) (lf 14027399367) (lf 14027399367)) (lf 811091)) (node (node (lf 86321931657349) (lf 116561320181844) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783081) (lf 9298239987019668127816) (lf 106114751783081) (lf 106114751783081)) (node (lf 8855446076609906966728) (lf 8117360104038119899150) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980599005)) (node (node (lf 33537051025429) (lf 1035953271707844708) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 107764153270298) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 1071964473789366298) (lf 68725718605909) (lf 68725718605909)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 10805829785) (lf 9371729701549977747484) (lf 10805829785) (lf 10805829785)) (node (lf 35738222010417) (lf 5903651732698609958920) (lf 35738222010417) (lf 35738222010417)) (lf 16846282987)) (node (node (lf 9597722761) (lf 878297595318222876) (lf 9597722761) (lf 9597722761)) (node (lf 12416589993) (lf 900815594529030190) (lf 12416589993) (lf 12416589993)) (node (lf 745539) (lf 84671790792716) (lf 745539) (lf 745539)) (lf 8121131109)) (node (node (lf 2080563219) (lf 1035935128356700206) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 1112485874110955528) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 120955809267726) (lf 14832804051) (lf 14832804051)) (lf 1148555360443678910)) (node (node (lf 88521223397525) (lf 5829873772398985314328) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998078618) (lf 135802840809520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 936856485370658848) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 1335331) (lf 7822320292945868685340) (lf 1335331) (lf 1335331)) (node (lf 12953460897) (lf 7305703361494888349704) (lf 12953460897) (lf 12953460897)) (lf 140203907735783)) (node (node (lf 11879587977) (lf 85771236081692) (lf 11879587977) (lf 11879587977)) (node (lf 61026184060967) (lf 1144016571477246010) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634058124478226382986) (lf 7305757406889440149516) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 991351)) (node (node (lf 10268893333) (lf 1026922978950807610) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460757) (lf 1071955126732570632) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540295949585891350) (lf 96766955749396) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3162371)) (node (node (lf 103914386137229) (lf 864785696656195608) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 120959433146419) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843409) (lf 13154779184) (lf 1843409) (lf 1843409)) (lf 3408183))) (node (node (node (lf 10268778631) (lf 3506553) (lf 10268778631) (lf 10268778631)) (node (lf 810742502202294404) (lf 1144000075715772444) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 56630687899719) (lf 108860778528776) (lf 56630687899719) (lf 56630687899719)) (lf 1974511)) (node (node (lf 14161240211) (lf 878304193193394216) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 131952939040880) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 8781641047976964751372) (lf 14027448463) (lf 14027448463)) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 963880284506996808) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1368215) (lf 16577036300) (lf 1368215) (lf 1368215)) (node (lf 123159665246360) (lf 6936696432321592819738) (lf 123159665246360) (lf 123159665246360)) (lf 3326221)) (node (node (lf 10551816850382935736334) (lf 7084261378811794538524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100905971885) (lf 16577593424) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876165) (lf 130854501072956) (lf 1876165) (lf 1876165)) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 105014166282383) (lf 6420223628153316507676) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 16577839214) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400242012121219110) (lf 990906280384888912) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11342651529) (lf 3391869) (lf 11342651529) (lf 11342651529)) (node (lf 1026919682631073924) (lf 864785697058848798) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 8486466157489772093634) (lf 120955406614536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132507191877809)) (node (node (lf 46732801187861) (lf 1035935127954047016) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 8264952088618760306734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 7305577264003856629774) (lf 53331750412361) (lf 53331750412361)) (lf 17114816731)) (node (node (lf 6862900449933387776138) (lf 109964249989192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 135802840530958) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 87971265249306) (lf 6241869851) (lf 6241869851)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 94568469954588) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 78074452492296) (lf 12953575583) (lf 12953575583)) (lf 16175112393)) (node (node (lf 13758734477) (lf 1080971123154092056) (lf 13758734477) (lf 13758734477)) (node (lf 1333096279248805926) (lf 1080958479844114472) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 13490512009) (lf 7305577262904345001996) (lf 13490512009) (lf 13490512009)) (lf 2007251)) (node (node (lf 117110136316053) (lf 131952939196528) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 9372081013107238862932) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 891820487888912398) (lf 14698586323) (lf 14698586323)) (lf 16980353213)) (node (node (lf 18143888187405) (lf 1135032459752079460) (lf 18143888187405) (lf 18143888187405)) (node (lf 864792845361676440) (lf 1071955127940530202) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 68725718556701) (lf 120956614574106) (lf 68725718556701) (lf 68725718556701)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454623) (lf 8412553052910864777244) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575613) (lf 8117261021547782684680) (lf 12953575613) (lf 12953575613)) (lf 24428642404)) (node (node (lf 11879440521) (lf 900805696709787676) (lf 11879440521) (lf 11879440521)) (node (lf 19998916642) (lf 95669055324206) (lf 19998916642) (lf 19998916642)) (node (lf 1925325) (lf 7305631306099873546252) (lf 1925325) (lf 1925325)) (lf 8389566517)) (node (node (lf 10671546515) (lf 900827139937992756) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299797) (lf 135802840481800) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832804037) (lf 8117261028144852451348) (lf 14832804037) (lf 14832804037)) (lf 17114734785)) (node (node (lf 103914386186389) (lf 6198817661073102192664) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 891816092325429308) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 8117459193125526880288) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 11611218083) (lf 954848890963263516) (lf 11611218083) (lf 11611218083)) (node (lf 811075) (lf 882808890184925192) (lf 811075) (lf 811075)) (lf 9372026984762366017710)) (node (node (lf 936836692953890952) (lf 878307491057238046) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 4228243471) (lf 1080969475228827712) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 936856484028481548) (lf 13758931085) (lf 13758931085)) (lf 2023655)) (node (node (lf 10268876937) (lf 1144021520219095098) (lf 10268876937) (lf 10268876937)) (node (lf 1515699) (lf 792710508217499660) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 990899680093896724) (lf 14430150857) (lf 14430150857)) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 8264952076524132401176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021045) (lf 130855037943859) (lf 139100906021045) (lf 139100906021045)) (node (lf 13060754226330580041762) (lf 114361021104176) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 720663361889681550) (lf 8264898035527627112476) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1071977670747471964) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 6912532515) (lf 8264952079822667284510) (lf 6912532515) (lf 6912532515)) (node (lf 8486466157489704943750) (lf 5682236762817187397644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974965)) (node (node (lf 83418980840614172431630340) (lf 1144021519011135528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446959) (lf 8855446060660679245876) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099144) (lf 7305604285601620901902) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2072701)) (node (node (lf 8043618172539877081226) (lf 1135023667417153620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 846775146168942612) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 8117360110635189665818) (lf 14832853203) (lf 14832853203)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3293533) (lf 1597603) (lf 1597603)) (node (lf 10625612834976808796184) (lf 7084333436405832597532) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 6493920521460625080328) (lf 17114325179) (lf 17114325179)) (lf 131956832239816)) (node (node (lf 1216014782356905990) (lf 878288799225069596) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1384615) (lf 9297942731852075089960) (lf 1384615) (lf 1384615)) (node (lf 1646789) (lf 8781316788803793485836) (lf 1646789) (lf 1646789)) (lf 2056403)) (node (node (lf 7822230220957885309074) (lf 139651064365182) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460905) (lf 9372081028500401651824) (lf 12953460905) (lf 12953460905)) (node (lf 8043744303020015894674) (lf 1071964472984059918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14093884496544902529086)) (node (node (lf 51129505521677) (lf 126456924405862) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 107762877915168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 8117360113933724549152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 12953329821) (lf 9371783744745506291740) (lf 12953329821) (lf 12953329821)) (node (lf 106115557171361) (lf 882793497021906952) (lf 106115557171361) (lf 106115557171361)) (lf 62129856897071)) (node (node (lf 14027202703) (lf 963877533110681628) (lf 14027202703) (lf 14027202703)) (node (lf 12684992653) (lf 1080962878159061044) (lf 12684992653) (lf 12684992653)) (node (lf 1925327) (lf 6936768482219049484300) (lf 1925327) (lf 1925327)) (lf 16980549861)) (node (node (lf 7895918115861830975622) (lf 1035935128759353396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716799950764785684) (lf 936823494652878856) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14295802005) (lf 7305631310497920057364) (lf 14295802005) (lf 14295802005)) (lf 16980385985)) (node (node (lf 121508719730843) (lf 8264852997332330070040) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 16577429564) (lf 68723839311925) (lf 68723839311925)) (node (lf 193520556802080) (lf 120957017227296) (lf 193520556802080) (lf 193520556802080)) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (node (lf 12148121769) (lf 9371954881531346681884) (lf 12148121769) (lf 12148121769)) (node (lf 1859779) (lf 891820487486259208) (lf 1859779) (lf 1859779)) (lf 9372022478413690945710)) (node (node (lf 936845490254872712) (lf 1035935127282958366) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 61027123585039) (lf 109962706485320) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 7674737324360576057356) (lf 7449747535) (lf 7449747535)) (lf 206716307161144)) (node (node (lf 12416393353) (lf 1026926277485690944) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 107764153155596) (lf 2023609) (lf 2023609)) (node (lf 15101239497) (lf 108861583835156) (lf 15101239497) (lf 15101239497)) (lf 3260681)) (node (node (lf 8117414157133615890572) (lf 8855392002071987912728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138605) (lf 1112503470458011718) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 990899682778251324) (lf 1876069) (lf 1876069)) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 9371702679952213475356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 76974940848136) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 8781641079862801956934) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147336437276676) (lf 3473791) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503532199) (lf 8855446048566051340318) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 7305550241306580729868) (lf 13490512069) (lf 13490512069)) (lf 1007715)) (node (node (lf 99516071190675) (lf 107214867365946) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155863667154990) (lf 9298239979323086733370) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15101206729) (lf 882793497424560142) (lf 15101206729) (lf 15101206729)) (lf 8389566525)) (node (node (lf 33537319477275) (lf 123158389522528) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 990890334245060628) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 936856484968005658) (lf 16846119067) (lf 16846119067)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 10805829789) (lf 8855220867485170778140) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 8117233999950018412552) (lf 1581121) (lf 1581121)) (lf 131956832010408)) (node (node (lf 11745222791) (lf 94568469520412) (lf 11745222791) (lf 11745222791)) (node (lf 1450153) (lf 9298194933431208296488) (lf 1450153) (lf 1450153)) (node (lf 14027399305) (lf 882790198755409932) (lf 14027399305) (lf 14027399305)) (lf 9224480056518695862450)) (node (node (lf 1237015) (lf 900827139535339566) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 1112470480947937288) (lf 483379) (lf 483379)) (node (lf 12544308438262509879316) (lf 8781541969884674048014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816703)) (node (node (lf 51131384569877) (lf 1135039060579942512) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 12013797408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890928797) (lf 8117414157129253093408) (lf 123709890928797) (lf 123709890928797)) (lf 3522857))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 123708011454617) (lf 8855301932278463594524) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559201) (lf 87970057289736) (lf 12953559201) (lf 12953559201)) (lf 13503584177088541540398)) (node (node (lf 11879587981) (lf 1026927927893983260) (lf 11879587981) (lf 11879587981)) (node (lf 4228259887) (lf 1080966176693944378) (lf 4228259887) (lf 4228259887)) (node (lf 1925339) (lf 96766418878476) (lf 1925339) (lf 1925339)) (lf 16443547829)) (node (node (lf 10330428900450345598996) (lf 1144021519816441908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16443187381) (lf 9127223304) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206549) (lf 8781370836397368541204) (lf 134705007206549) (lf 134705007206549)) (lf 139654889996480)) (node (node (lf 103914654638221) (lf 8264898033328603856920) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696767540) (lf 135802975191110) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15101305041) (lf 891820490170613808) (lf 15101305041) (lf 15101305041)) (lf 3506485))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15369314437) (lf 9298239962830412316700) (lf 15369314437) (lf 15369314437)) (node (lf 8412670170696942895236) (lf 1071964472581406728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856716849)) (node (node (lf 10403094675) (lf 107213927809064) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 1144030865128407124) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 8117504218126684389388) (lf 7449731087) (lf 7449731087)) (lf 8389615675)) (node (node (lf 50029859676187) (lf 1135014321366990912) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564839) (lf 1112510063635562508) (lf 1564839) (lf 1564839)) (node (lf 123159665344712) (lf 8781641052375011262484) (lf 123159665344712) (lf 123159665344712)) (lf 3244301)) (node (node (lf 34636831121423) (lf 6198817663272125448220) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472877) (lf 13959299123) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789637) (lf 108864268189756) (lf 15369789637) (lf 15369789637)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 53328528793629) (lf 954857689472204828) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 6936615357632695353352) (lf 8523341871) (lf 8523341871)) (node (lf 15504023721) (lf 130855843250256) (lf 15504023721) (lf 15504023721))) (node (node (lf 10537246853) (lf 1026904287253135384) (lf 10537246853) (lf 10537246853)) (node (lf 15503515783) (lf 864785697729937448) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 5682263784414951669772) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586)) (node (node (lf 99516339658901) (lf 123158389948512) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702697) (lf 1080980466855444564) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (lf 16980598973)) (node (node (lf 51129237069845) (lf 1080989264223535204) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 891811142845382682) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605853) (lf 7674737332057157451802) (lf 68725718605853) (lf 68725718605853)) (lf 3326235))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (node (lf 106113677910169) (lf 8855247889082935050268) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 6493947543058389352456) (lf 35738221944865) (lf 35738221944865)) (lf 8389533797)) (node (node (lf 10805698701) (lf 878300893853155356) (lf 10805698701) (lf 10805698701)) (node (lf 11879653513) (lf 954858790057574446) (lf 11879653513) (lf 11879653513)) (node (lf 181425459019842) (lf 8781343810401557757964) (lf 181425459019842) (lf 181425459019842)) (lf 8121131093)) (node (node (lf 5838725143) (lf 1080971124630487086) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 846775145363636232) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 130851414065166) (lf 14295916741) (lf 14295916741)) (lf 17114833137)) (node (node (lf 88521223397517) (lf 6198808653873847435288) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 891811144321777712) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 990899680899203104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 8855337961075482624028) (lf 319523) (lf 319523)) (node (lf 7121298999747529801888) (lf 7674638242969750470664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735727)) (node (node (lf 14027071625) (lf 107212853674012) (lf 14027071625) (lf 14027071625)) (node (lf 61027123601455) (lf 954868685662224448) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027432133) (lf 8117414146134136815628) (lf 14027432133) (lf 14027432133)) (lf 1040503)) (node (node (lf 10805780631) (lf 1035935129162006586) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 806225706555179020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 882808890990231572) (lf 14430134471) (lf 14430134471)) (lf 3195139)) (node (node (lf 121506572181645) (lf 1080958478770372632) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 120959433859164) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101206689) (lf 1071964475265761328) (lf 15101206689) (lf 15101206689)) (lf 3424567))) (node (node (node (lf 13490004103) (lf 3539321) (lf 13490004103) (lf 13490004103)) (node (lf 1026919682631073954) (lf 9372080982320913285148) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 98530627489893313900199942) (lf 8781541966586139164680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194321)) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855780697969049742) (lf 1135039059036438640) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714439) (lf 130851279847436) (lf 16040714439) (lf 16040714439)) (lf 16980599019)) (node (node (lf 10404369013426501156891) (lf 1008916280780783688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023591) (lf 1071955127001006092) (lf 2023591) (lf 2023591)) (node (lf 123159531028632) (lf 882793498229866522) (lf 123159531028632) (lf 123159531028632)) (lf 3162383)) (node (node (lf 88521357615255) (lf 8264852999531353325596) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971869) (lf 1112519963803762768) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547845) (lf 936857587298205766) (lf 16443547845) (lf 16443547845)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p26160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a245c4e509ce172426184c1092e12242af856114ba14c42b4854f0a9a3bac245445b889a116c1c14b1b86860d0401847379c621912245c4c309821224374848b19fe38846028d79007206d404b877d0fea20c42d6870f0e3237f422b87570eb6184c30686230d6e1cdc1c18351074d297624b84e509ce2c6c67f8e210b9215fc0b28d79007206d4124809714ba1dec2d0883310aa191258dc4c11dd5297e10282768b47139427384ed0a12141c27784f10976172428284c309823bb42e58dc91ba22ee45db8d19092e01ac244848b0abe158430a86171dde15fc778865d0e6a1ce458d86b7070616842d18169163a297c39281ee9de32edc5dc84e71de20e0c0b783a301de1a143ac4ef189ce332c26384c30992130417e82770cd6082c3428d8701de068c76381670bde3b7c6aa4eef89ce332c5db8bb9098e1314298854f0a9a355435b8039036a1cd404b877d0fea20c42d6870f0e321d5c3868db9084611441c14eed89ca13047108e151a7a01ac775c60f09321f0a720c4ed09de13c46968e111c06130403584c309463902774c151045a023415183189dcf1c3c3224ee590661f2a771c04b09ca15542394ee18072069c04b4205840a081c1c14edf8072027471886429dbb20cc42a4edb89ce02aa76cc04d08ed3b1e02084b108ed374e37986df0ca21cba667c33d023e0e7c1af415b82b6374c76c819111823b1c26c84c9011e333c2e18edd02ca096a667cec71b62176c66781a31bd1333e0478cd682b7333c6e988c10322023c7638ed91db63b741ac815a842f17843ad415b812600640138091080e04ac216815b042d3b7666081a31b5d3b6e6e9819109b213242a585c49ba73b640c88ec709b213240478edb1982328c0cf8dd319a93b6e76c81911d8e136426481a30336356c6e98d4a9db3024c6c84d8b8efa1fd4408c811097d333e0c88ec709b213240498ccf1af6374c6c54ed3813214346d5c77d0fea206a667cec7011e333c66081a11b55333e26484d90322023c6678dd38baa170a460c4d90992023c7698259049e170c76c88c11b16333e6e981a50346333a6e9ccd50342374a6c5c093011e362a460ced9076a3b4c12788c1012637541d68d909db3115c769431d81220c7276bc0990eee01ec3b6c8710ed9362e6c58cb30372363a76ac2ff053a1992769cec71b613b46048808f096f12dc0754e999d32223a767c6451d9b1e04765c88310a1146e04780910a353b1e76582191d8e1a2425bc4c9011e1344048851d096e03921d7c337075d3b2e2ee8ec69d9322444474ec78432023c04880ea9d8b03cc0be4ec3812e000c0be4ec18a8e11ca75fc67f0a393af671b87729d77200c43887829d7338e40574eb790f21f4a3f2c8910fc93ad636e86ee9d6704fc4104eb1834635121f3c09307ce0eea18ec42506393abe6a68ca5032a3512756ce8706953aae30586b6863b0a5418e82fe9d5313442648ea7896a1472744c3350d823a22752c53d0d6d3a2636e838d1d113a8e29285629d4305940954e9d886619a2749c08f05a1208636e86bf023a1bb474c88209cb70a9c722c3651c8a1eba6a9c3651cb61e92434c8691aa51f662178e928ecb1d943ec434b866a0d2a40ec889103921a60808093011e21a4049808f1d393a7e0cf8d7e8a37146c07541598ec6056274ec1a7032606ac65d4e9b867a0fcc1cd86d306bd3a6644888729d2f3a3c15647b590ce1ed274ac0930122083a749c093067e1c241de4e918ff621de43c88768ec71d8c43e465f8cbe0c0a1dac093067e0ed2747c7b510ce21ea746c33d07360d7a745c3970dba0cd43608e898dda0d24743ce8310e93a160a184350419084e2a58132841f083c1bc821290d321a40da8e73833e32c26a9c093011e39cc6a94e758eea220c3d447fd8eca1ff26a9c093011e354a739ce731ce9354e7398d4690d3024c0478cc91aa6066c6c243b588460ed2426c86710991d9e3b388690d3d3a0e44487d08fb71d9c3ed83649d031fec3d9c8790f6539fe448884690cb219c4324d41835e350273ec6b1070539ee37e86b69cf312e473bc16b011939d66a081af193d39ce3c98ca1033232aa3c9c1a3032a354a3b1c7630f2539c619f86e50e121ada737c16701190c16448882086070c0c1bb83049cdb098c1504e6b8b260622734c33f076e1aac1c143bb867e1c0c1dd4ab187260e345584e67867e0ed2732c6d10e51398e64d8d3d03723492730c1d50aaa16fa72fc45908960e0a72ecd3f09de34ea715c0471c55396e43c87de8f8711ac24542f18dbe107c39982f1112e219c3e14e59862a1dd444187c69caf0e947174e5591021ee2729c7791ca3217441647618ec21efa3ddc8830f75393e17080b09c6738cc3dd4e4d8e32191a725c2db058539262ae869f10462224435480191022002723c6750c85391644887da9c8700bc0118e418c1e122a71fc155046138f63dc88810ee538ee02c80b09c731dcc3bfc8810efd38de44087949c6b1e5c719c8830f0138c642a88330ef520de41c8836823b147c2ae4115822a04740184e2f8dce0a5c1c14e2d885e1c241dc42778a0602ea134c26904ee00c2715c4e708e938a637286631c4f0a7430c4e258ac605142bf42bd814609240f742b1857a0ac41c14e23870e0f0422042718bc6181a133c26704e200c2375c6dd0dd527ae1c3839113d5) (q (ReplayFast.packedGroup 6 0x2ff45fc84f31c3e13ac7048c691e5d3cf627284ed1c110f5e1eb8df69e77214444188149e73135c3354f3785a60c5a786c4e51e5d1e363b5850991061e321ebc3d70a123c32799c68909be3cca79ac37908bd3cbe2348f2f0b79142628485d11e621422799c4a90a3931a62c9830910aa190c2f78f330b6631a2799c4690b8e11e402581e49e6313842758ea78d123a9a797c5530a8633c2796c8710f1d209643c88249e570a541804f298042063c792c33f076d14262848e129e4305546fa822f0f2a22043d3450987ae1424786c7191c29292633e87528fa70eb43e98a488a1313c42848f0d017e34d2786c50909d20f5c3878dc91e1a07c4792843f09e234d427481971e4237d43ca88810f4e08bc0aa80bd18f93c366e484e90e1e3c34792cda11e4707342c985d30b853c362788d3509d21c3c7868f219ade077c2e98f268f5b1fd43d64f0d832e13ac05e8c7d087e023c25d80f302aa00dc78688710f1e04241a283c903021e540228881109e1f143218317063217bc16982a31e460a0a786c7991e4933c626e8cc78c7a18ec35b4a4395a6028c521450987ae14246638cf09e1302447864cf18e3233c26e3c43f046514261eb85091e121c3c67985db1e42164c6e38da101361dcc44087951e4a35bc0ea8f278a96171a792c4bb01e60eb40c04f23804602ea790c70f0976170c2de819103aa070c298809b1ade368401c80f30ee61ddc44088710f2a1e3c0c083c902213c262728e029d8b116c3ad4e6184861d5a284ce131b9233cc0d684f11a6a02442844e4188d2010425884748a130c2407580ef00be13ac6e48cf3087e026c3bd87751066220c3e587a9062e0b4c2844d379c2634ce2778e1899730b445734509817600fc0f8822f046612e477443d79bee0f5c65c80d90a12384a66ec6a50d5a1ca2663cb1d1c2932e61eb85091c26037c66e4c6985a2289252ec4e51cc10f5e6638dc9036206a40cb843f0322297463483d705b232e2698c18d0312170c2168d0f8e060eda683c46f0d6d0f5e0478d0f1a0e0f5c6994cc794ba31a42848dc9198e1914429885d105a0b6469884e309d612ec16d8d370cfe12d428e85c90ba216ac6994d3185b234c2663c43f1971325e0aa807694bb142452e8cc7035a33ca52ecc6914ba10fc78488830f8e0c5c322885510661dec04d82d9192d1fbe44187ee9a9f0e8c22f4c6998d202fc6a74df589763b126e3ccf3034236826a7cc69018a33766798eff18f90f5e322804301ee164c429818d10ba0ea43f883d7068a084a634c50918d2030c7094cb9862e1f1c653c8831e1131a62848ca719ba37d477f80c918d1329e04885091e420644663843f197206b40d481b1194e33c432280f70b26214c0c6885d07521fc41eb83450092084a663cdc5198e39040d98eff1b8e353c6288dbb08d212b47714f218c8a2154419877b013633ca78fcdc5032e367a63cc0bd018631e278ec53102613c6e1d683d894bb191452e8cc69e2f1fd43be45098a122c662788d3483f712ec0fd46618a8e16fa284c66103e212ec58c82011bee19146d080bf0a1233ca58ccdf71b92191442a88330ef62c6463e80bd1dfa33ca58ccdc90c8a214c42e882d1632385421f84ef10a2220c3e3831705a61fc43d48bf31c32024433081f109d63bfc67980451e2e06440cb81a91b4235bc10580f70b2606341db870b1e3319f439a866a9e2f08bc1ed815102aa0d146b781df0a9604d2789c85d0f553c3e3e383169e0f0b4c78983170f7222043e24cb9835a065c65c450983421422782c88310551f4e0518ad68d1f1f7c3e983650d1e0d32330c4f10cc234d258cc4bb1e0d19866fb8661018a31f43308eff017e33ca330cf0f012213ac25d8dc9087e19144288853110621743e38815105a0c5c18c82d3054602ec00b8023004a01a403386611e0e3852330c4e90cc2144c2488f048cc313bc70c867d17e62fd427585c91e2e198430584d70b1e164433585630d6e1ce4391854907062c641d185788cc313a426e863d0c7619843ac87530e461adc29e85bf03be028c746827c9e2f18dc2578e029e0f172c7834f1590a639442d54f1385a63c461d682c49e1f0244282830909d6372421f8f0911061f1c18b82d31e1b02ec785c05f01dd3c2642886449e0f06c42d54f0388d2139c0238f029e0b3b047014f038bfa11d2780c0f71cd53bfe01a85069dfb06b404d4efb806a026277cc4c70982183c34086689def066c7624ef38a9215e2778c34505053bbe01a807a9d87062c01083a901760b4c1624e41963a331a3cdc85d0f35354e04d877311021e540fdc3ad02fd04f60bf8181027a354c0fd4725808202322d1c71f0e4a1ada284c84f10aa220441987950ef63b0a283c7370131122e27685090a0e13bc27884bb0b92390427384e50b46122c01080171dde125c032806f00d601b46138d3d19362e245c58d3f006a116c7788ef3032206d468581651deb153c0964ef38986025c3bd877d10661fd442a88310c8216b42f7853108ed3bc62e48ef09ddf13942738bf51a6a386470a8bf319e601a40338eef08b6026c3bd883310aa3bc4322448b89ca139c2e4848b1c3238546798eef01361dec4198b1d10aa37dc32284571de31c3c7764b1d8e322c72777c191036a068c6b78da102ca153c07b804b02593bb633e875a963b06e43228a5d9c62) (ReplayFast.packedGroup 6 0x28ee2c987230e3a28ec1db818c947700b407e8cf0942b0c2452d8a3b08be0c341d08a14996b07c465a486b82fe00cc33c8233012213ac6db8bf91b9a10fc3e584e91c5a0f6625d8da5032e0eb41ec47cb9b9a10fc18484eb19f23c1c78481ad0ef60b4c41982d110aa1f2c3df87f30586191c18983db04ba17bc151834504fd05fe019867904660244338870f10d607c405c817f1b9a367c05e84e91906395c7918da49caf10fc0cb8f211ae6174c0ef84e917fa2fe42758ec10b8e135c2c8858f0aae3aac3344d9f9b9a2ff45fc809109d633e478381ad0ee61dd444088830f2a1ea46e385c903f6369463cc5931cc505fe0f8870f0cf2290c2748c791e4605fa677c2c5058e0c34002800b00ed05fe2748dc5087e1c3c25d8f1f1b3e3c846b681df1e4e17240bf4a439b8a10fc5f781f1061203bc6778efd035a1dd444187a9045e371c0a885c9097215f42bf814b1d4521ae38780330cf208cc048867109d636dc5fc886b09d2290c716c593039a39ac0c58021005a02ec26e82fd0c7a0eda521ca430ba61d4a521cdcd1b4a065c21f8bfd17f208cc048830909d61ce439a8e2d075a290c3a4845f06da0e841d18e571d82135c2c786690ac6182c77986b69d832ff45fc84eb1cc73c347044e578cc61fb4318486b9b9a10fc5fe8bf901220c2427580ef1e0e3c243bd82d310660b443e587bf06260b1478882c305460ea46d2825d0b26062c0c7803f04fa0a042fd85f5039203f474686b70e6a21aa6dbc0331a6f19e470942339a6e13cc70f417f875a05fc3ca88810f4e08ca6d1c2c1070536563b0879c8fc70d943ff87e2996b3c7c65a4d8380f601dc24881510afd1e5e44187969afb35f40d281b11b0535f66e581971b4534c644a8cdf90ee1baa661c57f0c72395c3174cb98c7218dc2f48618996b37146cf843f0f7920d623484e509660104760482d88d2137c23946838d06330c65a819919bd1a0e3418195035e3652341cdb7034635f2019c033071217742758f331be117663b585d791061dd228ac5d70a390f5e234804d08e900ce1c483d709ea1454341803301b206445c48c9b1cc606840d984e10bb2344c68580930b2603dc698403389ea12ec41a8d3d0e321914429885d105a16b4298803301b2326a019c64510aa20cc3bd8eff013a309c0198ec51a5920d62ec8f308d070e2406685148ba31c64322451587120f5c27a84eb0ba2145469e8d190e3206c4322883510aa1724419877b0136326c2718ea68a2b0e2406183890bba13ac1c48ea709d60f5c27985d107123d047a184c70d063d1421f83090a2a32e422f836d06de0e8c2be8ea30afd3d1639c82fd0cd53d0e7108b1d19fd3d066e780c3163a332a2e8c3890ba23cc41c44f3f804200940c784dd084618f47944cb1996206b40cb81b1197532c679f81b9034a32c279fccc903423612797c8f712320c2c489483589761c6441a4f1b918a028c48c43b9867e0ee2780c54b0b793b1623484df095a11ca6a9cf13045d31a621f831687130f5c27683891bf110e62fe828287130f5c27a84ed1a760e2405f8438909721e4425443987120f5c27684390f9b07c41008da519f2068425d8d5288730f5c27684390f9a2e8670d81b919f11f360c8809119f206840d98da51e0235ca21ec7f50f9910e61c480c507ae13b4641843907ae13b41c4843d1c3633e43c7c7191dfd10f62768f1b012213ac67c8bf917fa3bfc04d870f0ef620cc2ed87cb062e0b4c05d806900ce19f4762443987ae0e2404884ed018a31a42768c83087210f421b84ed19f23bfc01a85db01361c3c1e287730eea1ddc440888310e21e543b5878f174236940e185930b8239ac12d853101e203dc0a8810b1ae52e862768bfb17ee014c10c84f5097604f40c082a501e601dc5d08d729e3713cc2768e1e9e2b149435b4ba182a2075412d486b8cfa1d5241acf150c891f460518a8887130f5c27683891bf11a3e435869e87130f5c27a84ed09d612ec3478f2f1c3634ec6e68719036210fc322885110a6220c42e87a90f8e1fc441683db0b5a0d14298883503e20e2436687d11ae50e2627684f5071234ea41ac43f011e0c5c18c82d3054602ec00b802305061fb62fe8e088f7b0eb425d883487b30f643f887ed10ba22043de87950fbb060400782c68fa3041411746cd8086071407b8132871310fc1ed86cd07b213b418b8319045e041405e83891e3631121c4c38908320a2c19a8153069a1f4444487dd06ca0eb45d04f3d80460a02797c68f07ae13b4634ce1b163a33e2347c5d30d1d20d61ec817f1c6e1fb23e9c85111063c3a347c3d709ea13b46348f2f1a76023c322885310ba1fc442888830f8e1ea42768bf91b9a1f4c38e868f0322065c0d48da51ae6164c07b818d1cd610b41db468f887e166427583d907b60d1479e81f117ee0c5c18c822f04660a2c20c8389017a320c0aa81530d1e173443c88349e7b10fc047831706320b4c15180bb0042005c011827d014639ac1d68da49e5f31a4322885510661dec1eb8f0789da33e477e8dcc98d331a438783d70fa713b46e684ed09d23cf421f8bfd17f213cc70f808f09d6382479784d70b263694783867d1b4a2fe43e94f3d8322065c2e185931b491f4e3358e2d0fa531a61eb84f509da34ec1eb8f3d0e1e13cc27680911c3e33e46e681ad1dfa1dec419867d09da))) (q (q (ReplayFast.packedGroup 6 0x210e058884180160b0a41fc2d90f7920ee401871a90730b640584287806a0a1a419c09114bd20c63748e2483f713b40fd482b8a063d12413c5dd1d4d207e31e8f188f27066c3c942718dc209c2304c6e10c11181e37086068abb1b8c2ae411d8dc60472376c6dd0dd91cc636f87308e671b7c399472d8dbe1cb2397c6df0e5d120e23184828903118c240434f866a0d3a1a4c33506910d3619a834c88ff118c23f480f8822388a406c33f1a1d08ce11984ed1a651ffe27f8eea8f6f1ffc3db469f90f21a7a3afc8790ebd1fd643c88408f831fd43e0479f8fea1e7a3c4c7f50f111f3644187cc802b220c00a480b9072207a3d0c8390f4120264338842900f219c403468f91121a3a2c6c8890b19200e44488868fe7222441f47e791121f9a2f3c8330bcd1fc643888028f7f22043df475d91021d723f0c88110b11a7e436869e8fbf21bc34f45e79076179a2c6c8270b1912fe40684be8f9b202c25f47cb901e12fa3dfc809097d0d963f083648ebf1f7c1b240158ebe00523aec75d00291ef627a8e3a8f73010423a47ab88d23b1a3d4c08f1db51e8e20f8dd28f2b11a476c477d812639aa3bac3971561062e049818a830f024c0c3418d812606320c7c093031d123e235848e890f11ac2434277812209da05dc09101751dc61c989ea877b0cfc1de473d8dca1cf20c4c093031114be236852e8157023c055447388d211ca07fc34301fd0d7e19e835e8edf1b9c71346198dce1862246c46b0919122623584888bdb11bc2f6447188d211c223cc46908f111de234847688eb11a423a46ef89fe390a2b1c6e90ac5151623485448cc311a477145ff88d238aa2abc68b0eb1151602684e50aa617fc23c43d98baa0d8a1c5c5910aad0e162f7828086c713943304361898213342df43579066217a16ac5f30bf21ada160c04905010a4e030806307050a1e777807904ff0e5472d41fd8fea1dc20fdc4930a1d05fe23484e50a8e0134239413d80a63bba04fc4b50af900ce04f8df90cf200ca052c2b90705027e04f80c5017e029401986791c26320c02987cd017e33e40628c83006a02643bd883310aa191c2f7877511061dac3be87f510621fcc3df8219061212ec09e817f1742386c2d585ad03f60a8c18883db068a0b4400ec287003a09fa0fdc5310b92360a0bfc09109d6070c2c98ec31cd504f601a80990ef620cc3df8da5027a0c3c78840a5813e031427580330cf208cc16080bf0bb61c3c10c809117f22ff467c8c83014a31e409ec03501321dd4441876b0ee622043ca877b10661fcc3df8bfb17ee02b425d8da503423c441d682d705aa0f54677838b0279029621b8eec81431b3c394409f806619e40bf8d371b9a386c0d8843f17fa2fe416080910ce20c2404f81f1016a02e405080bd1906014c052820b041207ec6b9804301ee07140fe845f07360e8c09541fd918a28bc018830d14160a4c1c18169073a04aa0fdc4bb02aa00dc11787a90f56220c42e885110561dbc32385ab0b5a01e42f785c90a62124466140a583e2373470d81b1087e1ef46d240a19b9a06c421f8309097603bc783877b0efa1dcc3ba88330fea220444187f310621e543d483db0b5a07ec11783450a6204146d281511ae603dc01e8130813f00cc33c817f1a6e373470d81b1087e0b0411980910ce20c2427583d90f96027c0fe80bb0042028450189fd03121d0c79c40a1817a320c04880a5014602845438f4509ae3cfa0fec0bd190637345fc809105fa1bbc68780a113fa061c22f83a301ee26f40aa8d728143373405181c5150e35cc22f83a302aa272204fc0330cf205fc69b8dcd087e386c16081b104661f2c05e8c8300a619c41ec8bfd17f2024418484eb013e02ec010806900ce02840c484d70b2e16547a2866b0ac60e0c50a8743070a39945298a591d662942050c0910176019c03480bd1906373405280a3038a35cc0aa80a106d23d140b884d71e7e2772050c0a300422ff45fc83830a8a0e14050818f0e063ca2050c4d70b2e16543358e650ac61d0c5748adf1d662b8204fce1b1b9a06c405e8c8302e62ff45fc80ad01220bec17e86ef013e343c0c581870b2e00ac07d872907061b3c050801b03fa2882050c0a106ae0ae4141409f85a605cc6e680a3013e07146b98155006e07f4323884f10a2214c440888310ba1ee43b587f1058601dc1ed825d05460d1413e41fd97f617bc0fe845f07360e8414341fd8c962ba435e86eb10e6224444788470f4607f41b0842110d507f632581fd0e660d8c435caed04e2198c57246ef9b9a2fec5fb854514b629ec22f839b07460e1452089c50dde1b040aa8e87069915166e680a3038a2bac6b9845f074605544f043b784120e0a160c7191c3505fe019867904660244275817f10d607c405c854517f22ff46e6843f058213a452185930416073451d85c5142a06a41db8d72948710fc6d281970f79155e2c786b68583373421f8bfd17f202e40f880910ce20c2427580ef19f23c1c0d6877b0ee61dd44198881110621543ca87a90c8e07ec6e385ef1b4a1724168820b04120b042ab8a3b143a131c3a1866a8aaf2fe42dd84b919850b061848ac915d60c3422f82c11551151643580b902fe00cc33c8233012213ac6e28bed17de10fc52184e9196a164c10581cd1476171450a81a91ada0ede07b85450aae06346638f19076d) (ReplayFast.packedGroup 6 0x1684362853a9d8701b4761500989ce11ca803c039012e36ac7ee4f85839a3e12802c087074a05c273ac2351cea3b8223cc04708f1400e4188576a0030adc00e4fff854e3a3c3764fab81460b421a6c34d1d0621d47d54ffd80d614042444bed89fe2fb27fdc7f310e911c624b84709ff3005c76c4ff789de19dc28747f18fe2143a7fac1f104ed3fce0f9817a95d7139423841e183c204ba569c6bf0dd9049627481e301550466092811900612b4616a804d08f1084e19e834304252b36035885295972b2c5758ad107822b6a565cacb15a60f245664acb878a0f3c5654ff189e202c27f7c67d0c71343e19e83431a1d3fb60ed87270b813fae409850e9fd3175c40a850e9fcf05240184fe589ae133437386e50cdd1a6e76486df083e3ebc34d87da9fc71bcc7d2871b1006224a7a5c6c11e953f863f288849fbf12e42be4fdd89da143a7edc6e70dca19927ecc05100f53f5e03687c29fab01240954f6f862e0e247728f6e9ebb0124097812d067a3d727e9c293011912162b184850afd3afe27d8ebe9fa314c47e54fcf89de1efa7e6c6790a213ae60288eb89f97144c32184910bde11da7e4c3e503193f1e33a86449f8b068c2c3817c9f8706d45108e539ca616a22e3c059090117062e084c50b8d3cce0c98f329f83065404d4fbf9e2e21827dec73701391df60e1877c9987161c6614fbb9b5614421a9c35302553ee6029847e9e731f3440a478b82aa064c079810b0f161dfc71b8f389f6f0a341554fb58d7a1baa7d9ce8108891c0637f870109b93ec611e80b904293ebe20f872e9f5b0b6c1624fab8d821bb27d4c6fb075d3e9e36285a70e353e96379872e9f47105c2214415882a110a7d0c4df0f713e7e1ff8cce9f3b1b4c6674f9b87261bb47ccce9108853e5e33c81fa9f2b13c42878f7501613e4e3f881fa9f2310d439e4f8f9c723d227c6c5bf0b8e160438787bf109e19127c5c6070d3a15727c4c25f05220b0a7c3c2cb01551f563da87d49e833d044e24f858b2616fa7c1c4d70b7d3e063768e9108813dfe02181df0155395e01b8e569efb07144e24f7b806a3de60d7809682db05b40af838293931eec2eb87cd0132160400289c9031905e63dd85d70f9a026c04c8179000a0b1a7bbc4af1be1043e778810e9eeb1e2440d4f7383e602ba7b8c5cb0a1907f60fe881a8bb3014c01a85d88fe31fc440b4f6f9032143a7b6c6431c6202627b5cdab01313da62c387cc9ecf00e404c4f658efe1f127b1c2d90efe39544208e4e9ec300840464f5f84f204ba1b1c57506c53d7607a838287731c0c1dc411b8062046c1424f5b89e61f327acc5e90d6d3b6e02184e71db52b7e56f86429eaf07f440847e38fc621fa7aac05909ea02ba7a9c56109113b6e2578eda9ea312bc3304f4f85c202ca731c18d1cc60622791c0651e45393e27b8e4e9e9b1dfc7a44f4b871a1bb27a4c2eb0f793d1e2e185bf0da21bfc35b4f45894621427a1c6710c713d06216818c9e7f19641ab87869e7301446fa4f33806e014472b876b0ed21e5c3bf8df49e6307cc4434f298a8e125c2394f27808e139c2a384af08e53c8e25388509b470acc6d14f2182de05841c14f1f8bae3b8278cc39f06bd3c4601580f105060d140844f09810e0a0a783c2fb05fa0e0a385c4dd031a1c2c7924eff88e611d42f98d369dfb09b40184ef58bfa1e52779c5d30b7917660d385d91cad3bae03380690705165602684c50b2e165416a8478876f082c1db4ee3831a082c4064edb8a9e11ca65ac58703e632d40be4ed980460a0a763c66b0c3619ba762c16902ba0e0a71ec2c71c7a026a737c03d1cdd21b60e4886c9d8701bc1c14df583e637d40574ec181e6042a75dc0f7007a3aae2a5816702593a9e02c84f503e60654751c0af1c72025a743c55b0906180431a4e6b8b8a0634731c42d1019396e02880789caf055403c485189fe21423cccf2d0f31390e0258ef49c77099430685ec9c5b00ac14042c185820d7a09ac4811d761ef2097c135003604ba715c2010175389e2ca86b694a308045284e2588562032711ce23012d17662ec80969c471ddc3b680789ba71dcc3bf88789b8f38e43de48438ef61dcc3b0877f1085371641f87810bae026a6dbc75b0eb21bf439e4237846e02ea6cfc42f0e121cf243cc4f710f10d9642683649b07153c23c4a5f89ee297a6b6c79b097d34de29f854d0d6d0e1612e8384974301042a78ba09a67011c27384990bfa11d2687c043026533be2f0857e998703cc0cf817c996b1e6c3c280ae98f31c3c3234bfb9c660b0a5fbc6d50ab12fb63078486974312c42394aed80ca00c2574c56909112b9616c8ae50f0202c2572c7bb05b21f34570c01305852b7e3df884e95631f044084a5f80a2393a440c265110129662f0857c94a71a3c4244a51837a2712521c50100d60b4c05d4a3b84c600c2510c1b50072027250ac04b08f127ae71b858713d605f2501ce370b0e06044f5c0110f7d2786300872b0ca927261d482c6938b03dc0c44891806a025a447c4e50096155423c488989fe183c334488780a202ba441c4ff091122062fa860b0bd921e602882eb016121c602880b090df140403580ba90db03dc096486b8b1e16442fb86b690cf0aec046485f8e1210bc792485d85c21ef242cc009015d2156170865a90a7128c3e148518c1e1f0a423c06b0ffd)) (q (ReplayFast.packedGroup 6 0x23b679d81fa8b6311a42a185b119e112ae27786730a1d0f5e25585fd07ad23562b28486913f012c6c148518b26070c1ec47f989ca3ca23ecc4e91f091f3e0238547201119b62788f708ccf0fac71244cf8cda133c333472d81ee061a341c46b00de28ea25bc6f70e350f9e049808f07c732c434141278db2049c78c41db823e076a1ddc2910c9e09c21c8c6bd069f0e5c37640198032248218ec39915a500661a7896f1346006444a887702b6241413787f882b70e5c75a40198126056c4d38019077e0eec18e895c869f00641df834f065a3a4a1a7c15b134e00641df8093077625741e0894b078623547ce889f07c6264c116839104de24141a789ab083a267c18884450fee3b2483343e38126056c4d38019077e0eec4ae83c311aa1784839434f8126056c4d38019077e0eec4ae87430e821cfc4b789931346267c1e1841107820f8c1c988d51242252c43f8f9d04de1ff444f8905045a0c4422240298ff621dc75a4019896e0d3c4b7801912ba0f9c01444b7896e3a4c49044b7869e25bc18487cf07cf1fec43b83e393460e4c75a434f82b6269c048874313560d3c4ae841d07c60f9c22e831d1d2a224c47687e71f5234940f98db887cf056c4d3874313560d3c4ae841d0e9e1d3418e88930fce3ea47688243049e41ac47643e382b6269c3a7874d011e024422a8457096d0d3e04983e3077500a6208834f132600a439684428053056c4d3822b11aa1004490401982b6269c014801920be0f9c14247cf8126056c4d383bb12ba10443968440863b056c4d38743135607b620e885082b7268c35d815b063a337c445415b8e1e056c0f6896f0e921f644ae808f077e0f241e5892112962354168845d20a50c760ad81ed12de268c35d874913261f644ae86f70126023c38d85990b4a235449083f505a211740f541ed82b61f644ae83c5082207b44c9831d113e08b47cd89a2863b07b44c9815b0fb2257420883c5012602444d18f9b0432089474288ec83db056c3ec895d08220f1439687cf069d056e0ad896f063a24ec4cd83bf078a07b24cdc15b0e1e1d5c4d5815b12de105c1a787f709a33b24831434f8bc21cb42ee808f0122266a18ec9ab02b625bc20b808f01220c741a784d10bba178439687cf1337110418480ea8f9f1fec43b907713451cb61c989a2869f0d3c49044d182b61c3c3ab434f879e09bc4a5431d863a1aec4d1431d920a056c4b7830b071e0c744d143238ba63c0218ec9ab02b625bc20b870f0126023c376875710fe17842e987fd08820efc1e881eb11a9056e18e815b12750c764d586f301220c74482834f0646268c18186bb072e192c37688731d921cb21a7c4250642136c26880911daa0c0a0adc9ab0de61c3c047841f1336267c3d188931d061f9c40187cf1f0224840ad8f0905a20fd44ae894b077e2354363871b075e067c1a74f81864e24823e7c905061a1f3c460499b883e1bcc4d186bb133624141cb86ed20ba21ca4cdc9a3133634c47d7499b8ca6188c4cd41ed83da25723fccf4b12951f3e19589208a37350c0d18ca2870f1b047c0415b8fb226ac82f89a7011e0b441df83df07d20f944b788d51296105c0ad83870d8e0d243e78e831d921fe47d284430a3619d44cf4f09811e0cac828451b865a023c01480190122086428d80e5132608ac11688d5113e0fec78450778d761bb283ac6c7069541ce20085b920e5419e37d84110122419c397893b0c960c6c18150738126023c0f588d507861a0a838c11f03c941be3f283aea0db0ad4140506b82ea2352834cec91f49419e32886fb1f5d07b604981eca0cb1bdc1d750638de61cc2215c42b077941862788eb99d72224282fc09307d60eea82ecec90e61416e72a82c4a0b31bb438d9057900621d2815c4f720553e6e35d8f9aa0ab1c9c2e1505389b21324049808f03ca07ac09485bca0a30fbc168504f9fba36ac04d48518df61cc23afc49f10a1015e02a80570ebd413607981109f670b8c1c78fb3054d374e6e98890a0971b640948e8c849b1ecc15341ed8856399a0edc093011e079412681ed023e1364264839f03b60d7c7ce86d90b793aae01e8f611d5541262a5857ea08f06bc04d5045862a0e3c18b504383c640ca820c1cd015540fe2928562a07b0abc3098e6ca07701ac0184f6594be0b847b24feb8efe3faa81cc2d9206f20e47b2cf65062940ce0229032a06b172c2885033859e02aa71fc1ab1c7d40c638e86b680f7014c249807b03f540ae81580b09e9b3d34409502f89aa00c2816c05503ea02ba79ec0171e7940ae3c383570cb51f0632c87c110c140a627c84a10f3b01943e1407b83fa01ea25ec49303f607f409e4181897a00440c083ad0f3a1d841634181875a06940c0502781f607fc0c4502586b209f27ddc06b10a1144e7dd8a20848b091405d448b8a1e122c289502389de3842810c04108ed407e38c8fbca03b0a3480dc5e30c1107de0fb88868c2b140c03586150f851f7627786730a210f5e26f83d68f9713bc287479b912a1cc225fc3ad097e1f2c3cd87610fb9102e1d4870f0815406621f831882fb161c0cc817ca02f06b404e50158cf2144479dcf3b0c852bae257854715d53e267c482708a2b138428a501380a61202808c70f0c81403e3528558a01b17742bf4e539ca6026a29dc49907ad14d629d86950a69047609f811ca017) (ReplayFast.packedGroup 6 0x456e2e9915aa2c7168c3ad51618bde2baa8afc0530bb2339c3398e5703fa1f2a4f0c75313c218ba8aec3ad1b2d456e029868b0aee15fc2ad8151090601dc30082a30c6d45666b68cc2a19f1a2c8675157872e0a9a8aac7190b5d36562348041163505ee6ca817aa2a700fc89d5151897218da8a7c5cb199545362778cfea26b1ba42bc50ef8286084273ec1af1ae132e63558e7c989b44e465c440383a60d642014c41a26a31346164c2b985631040cd8c30933f014472b43b18a7a14ba101c203076243ba42cc1f310b205f2250c0650942267a826c3452099313689a81b3189939d60d38e74a25b13e4896500d896a40328a5c4d70b8945262778d3ea28f07cc0be5145894e12228a1c3591b0600ac0b3812aa28310a433550e38686438a89fc1c7138944f61699126a2770cf41a0827ca2731b9c31b51379b06008e01190f6a26b069c0d68c30a26706bc0d38c36a26306b40d78c6a9d27127c749512f8bde43f625a90fc8a2b12d428a506fa0de1eba86ac33d21a944b624f851ca2570adc1649126a25320043b951278d16446a892c68b0c61448e164911aa0e701a483951218d1618e288fc3ad223b0b1c007817aa23711541995119893a1f0a7ffc3971ffd445e1bb8618a22b0b4c421511385920cca78cc6d71e31133e37284cea17f0d6485f8d8287b710dc1ed4f3b85923cea885c6e50eb11036164840c983f30940dc8c1ea2071a2c27f860f22163f5c88182b0a22319cc322510f8ce6190a886c4f705d6210a885c68b220944263ac875b220f1bf4219873c9c4f389c0c748439086026280fc1b9203d44163078636a2070bdc39c84cea20305a42a8857e9d4b152475250ff80d6122236fc6df0dc219520e7c593039e170a87ec6890c71417e1ac905e8bcf09842f350fb8336025a7b6c6731ed943e633984ef2011043e007825d021d43de0b38866a1eb1954879c72b0ead43c62f08758a1df070c82e50ed88ae070412d50eb83aa1702096c1650a9604b2874c30b1439439e2378265006143962b1857aa1c70cf409850e18ac615da86fc593031d43761518feea1b73a643974e599cb2026286cc4ef0cb107860b381e0a093059c82450d788b617843ad87590dfa1cf47c8843310dd43561cd8382a1a7099430c50d185763fba867c5ef0c7143367b58fdc8f331e6408841d182ca074409550cb86aa04ba864c7190c91431e137812ea18b031460b47f18fe23ee2096c1d5025920ce17e883290a714044294f399e72143a3bec2010ef9430e093835f0da61702860c42506013bc612e8ef0a0f307741ac9079217f00ac7ea50bd89e61efa0f0c54b03c142ee0528630a173077c2df50a59dce429285bc679203142d613285eca167414430087c2a1630b6c82d50af85460a0a856c52314a542ae5678e8915f942a62778c8aa14f152c852c4e903be1712851c43f21430b6c18b509f909a21ea566c50115994276182855ca1370aec84cc4b90c69425e1fd828290cf00fc25c8866a12b161c7e750939caa0b0a848c42707ea117a847c3cf1d11423674782aaa11719c474e50898c02414278ec0f11e39102621b8408a10f071c0c64a3b850617bc3214185897228ea0a3c147030942162c381a5097d290e0f88a42a10700ac13e41e186b20782840d07f10de109c21a8756a0ff10cc2128756891f140424750538b0e414a83ec00f0221252e2a58ec11295414e0cc85a88fb3414c2e9871d0e463a943ec4e6d876e1844736504189d24102159c2b30c2218da736c3b7017239b283dc587206a3f3c4095079859e360a052c2af014927ae81a89eb102503ee07d818ea0e71844736506d9d961f1a835c197097d416e21f83ad062e416c3e2506781ee0714096505f81ee071c7ea505d8b26062a829c4e9039a351e2e98d469e8f3d1c26e47c185b61f04725505185b619620c2c42d030a0842825c65920871f843e24d859a8e1c8c1c54d478b8617042a4838a9a83024402f803f16351e4e3c98d41034e06d46c24d418f2635046a34efd84f63bf2716c01b1c59409619e834105093e160f78f8503d510361ac81d308a61032247c6e70dd201ac2474c2b834206cc615501789da31f2804cf6b0a1d3fb6373848e9f6313cc7dc4ee381ee3b8c4e24fa98b0e36927d2c343067e06327d0c5dd0a393e7e07b81c700920d640994e278b2e389a7cec01f005e09f27c2c0f7031d3e06374814b07053dfe37386309e770d6400e4f299b5640d277fc4af1dfd37d60c98df4996b066465a48558cea215219ac0370669060600981809e1300d480b478b806e1e2a218c4311f61179e23385e69e03105c83145c789ea171a2edc5db1fd93b5620e8fa89da313a47bf4ec189d2410a75dc3f120953aae023900888f3139c23c48818da63e7a31dc63b11010b06160801c9d3b12e431c4337866e0ce416341c983923aea74ac14304293a4e27c851486a705a41a94e859d3a1992735c03f20d9360e02490249a0f153c77a47a9808e1ea219ac33b066a04260aa81088f73126c3dc4cf1895a3e8266fc4ed0926404a658c1c10762080c0c34a3b9e4202324d5c1671d55269e81a89a39b56411a4cfc4f909111fa643b87e89337204c3bf88150f760b6442088389327045c018496f80d63d124aec46d1a0d252e27481df01ee164c7358f7c927712bc78149218bde4052482c1931d81)))) (q (q (ReplayFast.packedGroup 6 0x63c2c08b59179a2e6438c815511561efa3d3c17d17491e2e7118b9d17461ac4354833f067a1ea4166832b0e522e6c38c81b1149a29041e08a5a8cdb1ad45bd817d09e21da440988290f161e9c7118ba31672172c33690350fba12442498671174e2e745cf860f0f520ca431b47a78f4e2e8c5a981c500a22e5c72b84911e062f7a3d3cba50cda12442e5819106e20dd419f834317c63aac29885a90b022bb23c5c0d316f51ad65bd817d0a422e920bec4f103e627ec0be8b750332161c4438b311dae172c35a83750f4e204c41482310cda1f742d4815109222dfc2988f2321c905f60f984f1150a03cc3c58587196a05f40068d6c93df00ec4f7478b8f16034c5a9478b9e661e2c24885311d562f7a542c0d315093ca62788f68950b2a145cb888716692a160f984f100862a145a985cb0332161c76b87a7105208c42d481510a62438a542cc03110f13c40f988870f0201442c38cb500221f324fdc37106ea05cc1068b7b1d823ca40f9833f179a065c4fd80a315093dae40987dc91d301946ca849b11d13ca61d68bcc9daf1dfc71b88589c470dc41ba833f068635be10a818695db08540c7443986820cf421c4a43856a454a2eccbb71782290c5f1846901220d041a185d900d6013401845d98bb22bb42498bf28bb3031c5ac8469012217640258b1b009e2dec025833d068600d42a78131026605440c88e228bb32fcc5768b7b0bb22e62683cb4309262f4a576c0c716b1290e0608bc093df0d041a1846b15d914860e6852093d7077c687408580be365203fc07f010a2c6a363c6c7096d214e0798cb48a43164c7d242f59c62443a117c85305ea08bc0a9852119e527862a78f9e8a43031c63e867309de14847018e150cc212448c049d9833227aa429c22f224a0bd44298cea914b00347e74853a2b600d47b58501094643fc2b0806b10a6184c247864b0fba17245f1868b21390bd60a982f51c2514ce07b83b3210d12160d8915485eb08bc70484971a0d08be117815313c20bd42428cf28a433ca47bd44858ce6031c6b784ef0c9645e48b28e14845f08bc17a89e1018e30e40638c170ce613bc32580c722f24594643422f845e0bd44f08cad006a460c2428f6b0fb912162e58d74845f278417a822f02aa01ac280848f0ce6031c048849921fe1f0c30085210fba14cc40c81ab03260d5c86c82d310de140424c90ff029601ac3e1848f018e02442428b751976082c1588ed68a43121429045338ce61f7440c881b0f5a0d5c1188a4321b114862e58cfa890b15843398599090a2bac2a385c90ad6186c30f89ef0fba27d445289d910261afc7e783970dda148443a881d0a651216306855f0909460e02687f885eb031c6418d7305ea33e28b3c6d70d6d3b5e345849923050bd617a81531c250bd677087791e26069c01b815513c201ac2808ed705ea08c40f880bb22ce0c948b542f58a02126487f855f0ac201ac3e1860d091e192c06380910b92121470d901f1bf2115434582f49daf01ac5fc8501093243fc2b087c30c26123c32586711dad121623484e515d6151c2fc8484a30717f431c509d9cbe0bd276bce5f05ea172411881f122ce45aa17acdb70eb20bd421a886e890b12140b8836707161adc38085bc93c3031c63a8e090ce613bc0a98ed71ac6339477081a70ef6175c76e8357102a143c28884910b921a2c76f86450bde1c3c4f04ed79ad208bc6754557835633a2117c15500d6140433984ef1dc2069c3bd87790bae0d5c78988150a1e144424885c90f86180486c865505a61cac43781f1045e10dc2ab47ed8922433a3c8c3b707060bd405d41538182031c0a98c5702a61fb40808ed70f22054c6e64fb1a2223b7440c81fa9daf054c6654791806a124c02984f308c63b5c04c87730eee20043b68fb100f204ec1ca87bf02ae148c84e8790a30300d487c516fa12a204a0a9c7ed224a054c8adc0c718e921b6867910e82a703040a9436386c621b20a9c7ed02a644962fe8f518096153c25784769e1319cc476415382a645bc67543ab832a366207cc0f902650ba626685c482a71fb40a98e09050f0adc2fe8f3a82a737e43f68309050e33e40a98f090ef63b7424882e90e32191c2f7917485d3381c15b9124850f37e42798309050e00d40a98f0909221dcc3bb88010eda152c8ad42879ea2339a0a9c05309e600d4784877b0ee61ddc3b088010eda0cdc80980790dc218140a9828705d20eac16241fd80a607ec0fe8e56a2ff12443e747ed81821fb21d8c0fd0761457e3878752a1870e7c86147eda2be1fb48b98ce6a2fb12440bf47eda2be031c3f6917318e144962fe91208fdb44948af87ed092245d615b9120a24b0adc8af912522e23592892c5d9056e457c6de85fd22fe457c2fe8d51056e45b42798dcb14421dcc40090130c0244928afd17522be45f28bfc491224145f60639173182545de15b917aa2bf45dc8ba849322e6457c652517b895e44828bbcccb22eb45d48b79176a2f3172c289517789e6031c8bb8c330ce645b48998c371e52026a8bbcee10bae20540d382b709561244339868b0c7217bc76f5175818e45bc6279173856e45c6345916aa2df00d424990f8a2db17f4575516b8bfa12bc31c50118bde40428b4c2a3224d18ce2578632a2cb12bc8b25167863e02ea8b2c5470ba61a2c2bf8577028a05c41b483a31b6d) (q (ReplayFast.packedGroup 6 0x218e76586468cf71944397867b10ca225a425c64f0cf6218c42588770c0e1a4c376470b9cce3c9407b85970e1535860288ae49aa73f3c7b54d41827639221c3c3cf070d2fc62638bf085fb0bf413b46ad8d5a1abc2b1837d0c31091e21382470429249e51e830d14f124463608ead1e9523d649388f5061a244224dc0410936019404646c787921b1a157c2af20e5349611c90909a1f118c7ad485589ee21522c7c0f71e8110e602684388763163c1d84ce1872e41da218c143086116d62828f6e8b6316d42d8470b81261c2a08dc049023531b600d8f1098071f1418a4bcf8e6a199259fc4ed167e21725d1c5fd0f552e7e02882eb1fe104d6335866505a6180409a4b9b8ce64362574c463217916a6729877b0bae14c476e88151f9504f609e8d61224a37c209ecb9b1bf22ba46fd8ba31b722e7c67085a91a4a04f46f884f122f219c433c8dd5179b0afc8b54ba38b52349409e8b9b1bf213c45cf8ce101ba37545d18d6100722d2a5d1c13d1be205ac259854f19dd16a66f8813d0b5220d46fd45a9827a37c402080c51b72031c6ea8ba3173637e45cf8ce1179a1dec3bc85d71dba394440a81af206a172c25d8fd10b512f3609e8b9f19c203148238db895d304f441a8df08f73126c03282bb0bfa1c943dc902109822ba25dbd08913dd2e7e09e8df1170712cc781413d9be204f449d8ce0827b31b401a8b9b1bf22f3c5e680990ee61ddc400876d173e19c433c86731baa37f45c18df1176e37dc66f813d0c020a8c5e4c4af0c6d2ede24c9102973f2e6c6fc8c6d006a02642eb88150ee61dfc3bd8edd012a07ec6fb8bc91be212645db8db901ce08bc5cf4bb7973637e46368bcf179a032c69284f100a202c41698c031bfa2edc8884c038ffe1a0477c801711122fc631e8efe979331b401a8099012a2e6c0748df10bae20546368df903f637dc0358dd501de1dec1ab8edd09321ffc4f78dfd0c0213bc7e387dd21b2195438785c905a61cac730886e978f141c5dbc70f08ba1a2c10b4ba789e219e44cd850e974b128c8814b83973637e45e78bcd0922124c5c14ba3973619e46fc46339dde18041518632973f3eec6fe42ff9d0a0bfa5cec4fb104d2e0e8818df68097012c5c14b9b87ae37c25ccc49f1d7d2e5e27b8f4e8f0b354c3c244a989521f3a5c7c4a902fd2e3684b8280970712a42a7882c96ff3c7c3c045338b2e14ca5bac0391dee3af487d4b5987523eb25a5c2d910852cfe33b877f102640d259cc6750ba12bb633c8ae3a06a205476585d0959738c48234ab18cee13bc2884a93839640ca546c1f31ea92a1e04d877b1dba191a3eac3490faa0aaa542c04906b20a1252dc03f1db2023252ac1a3012d0526296814901fd290e0228f869483174c82a4a3b80662f620bbcf9319bd05d627881790f02026404d80050002001c057817502ee27aa4fdc04d056e10e24e4c5d709e2026404d8007032227220bcc5d70132001c0bc49ef80d614043e148f183aa059447849eb95620b1a4e0cff70cee205480487bb1243001472548f389e221c2478c54b025d23a6251910491cb20643e541d1867a0d0c02181d091c702441a0834308d640ea455c16b19dd1e2e2b18a588a1705ac25c8cee82fb0dd42b1403382fa0d0419e8679006600fc285877b1dba0aec51d450b8f1600cc0428d4109a62eb4285809b1f8206447d28b9c806700cc0be885986121e9e28280ee810b0244042478b8a0a05f4184803301d50d9e16d83668d6b222c43b8f4a8cdb3c2c13b450b80662dea1b3c2d91719088e4a883c112c100ce0198be2843f13c44cd8f96841b251c744898680670d0419e804700660b3c2fe828483fb124c0fe407f8926395a019c20d02fa14145db80330cf201fc285805f07122e0c4cd90351e4e2f2203fc17d006619e4106804f00fe2f1c0358b8305b21e2c7ca407f82fa00cc59f8679176e23b424985ef03fa11e42a78b8e806701fc0be8bb7087e0c241b8836708be011c106850501da02d403580330cda028c10f86b502fa19e421f836706820dd419e81710436172428888191dca406415189210505087e19f833d151a27f41e38a928437087c111821b14a9087e4f6821f138119b635886a906ce0dd419f833d0f522b2c54387290b7219b457181710446277203fc469011e01fc781478b89223c0a35ac54f1a1d19b62aa89ea8bb317bc720417d978217640be8bb68a17023c4f7420d811e11a40238b1a82fb2e241b883750cda05cc106817d032a07cc278809b0ee61dfc71b8f5510b21ad42858be311d220d45f8450b82fa19b40ca809b0d6a13c40f987730efe02bc02787791e260dc41ba8173041a00fc248834106861e2c1968329011a0544118850b11e223cc018478b91ca238c58d46b58cda07cc0be819520c22d62336c17d0cda01642318ba509e20cfc1a18e230322026c3b9877f015e07c43d3818e8cdb2e94336817d1c4606443c587730bae1dfc40a86b516b11e9e2c087be8d6b13c419f834320c221c40f882d30d6a063c60184d70b9640d45f987dd0ce22224602478b8322026a35ac33f0686437a336cbf3174a01940498d9517c505f65bd817d0596290a0bec6b5180605f45bd86b50f1619b404784f10d621aa41b3834106ea0d0c3d381c5039605c439488ab009e01640288b4b08d6011401848ab8efe0cfc1a180af03e2) (ReplayFast.packedGroup 6 0x39a404983e31c92180431182f3086e0b44129817101aa29242ca8993089a37024c9ca6d148a29bc46ec6eb0d4b3a640f645959a7a37a471084f70dfd11362e58e0887c7049c2bb4361828e08fc213839f0e5a0224226817085d322ec0a3823f084e062c266818700420e7c396835f0dae1a9474d8e690cd61d4c2ba856b06c106de11f8427117639a40a3839f032206dc3a882e90e5a061c0c5835f0ad6008426684d70d4a1b5c2ba866b06c3122430c862e85d3049c0498e69117606dc12b87510e9e0ba42e98127032211e41db42e983220f8c76b899309820ba20dbc191047e109c45d8e690126051c09388dd036e1cb42ca83e30b8235b41b0874d132719ac168813d132628544c78cb3035a35ea50accbf035a36224c9c19703423304666898f8cea0b6c562447988f209e43d445ed810e18d22cac191024e16542e08147047e109c0db872d024623742f684e7076d17b60c885c1015609e423c83b78bda2ecc1db45ed9bde364c0cc8db48b2b023c0a3823f084e06440db872d012623741bd88bb1cd2049c21b833d0da61d342ca8ed11ada15b4274836104f209ac4c985bf142a19ac03e8581071617b4300898f01da3a4c038498f90de030c119813d16d630f44c78d8d032e36b261ece051b863674231906a96d7365c0cb8dbc931f19dc37fd051208642822cac191012623743a686d3028e08fc21381b70e5a045c09188bb1cd2049c19e87290dfe263c043826f0b2a02ac26084e30cd630f24c7ce69117608fc21388dd036e051c0c8872d01261d3436987290dfe337404781170246049c19e898f0b2a02ac26084c309c619ac5b58efd00fa30f6076886f046604f45c08d7c976706c40d28d7e970337746e08aed1c192dae31c8f3d011202ec076498f812623743a6823f04f218e404484b5094618c4076882b0c3106de46e8191218606dc4c7813c836f04f40db81b11aa92d8616c905a931f373c0d48d7491bb113411f48cb988e30540d08c6a847f0e7c049823e9177024c1cf8425047f117c5c090d484230e7c4c98031007e05c20edc23f084e0842049c1db024e0c2404982b706560c84224c449144d22c61cf8117131d1aae45e828b116511265028a1f1cce28620edc1db01120dfe1cf8bb281271a2c04942f39c5a061a160c2630501024e15b82c10dae112435586e505e6024c394875281270e7c15b82c10dae0d7c22482f306fe045c2fe80930322076c0938ebd06c235b47ed845d0ada3bf404084b5094601c45b08bc5035a2ec22b6c4c309a616fa224c33d073e0adc16085f50dae11241c5835f022e076c0c881270aea15b42e0852f206111261cf82b705821b5c1af811704f60cac049819103b6051c04484a311620ddc22480ab0182130c0388efc9163076c15b839f05821b5c1af85fd0112094c251814706560c8408b819116d6187413d85ef0126435475680ab018213042638d6f0cd204f46be83b70362069461e8d811e1236221dbcda7032e36fa160c6311efe0cac049819103b6051c1cf8bcb04a602240b884b50946048c16083b70156030426084c3098e1c2c73480710cd6434c4c943b7822e06441cf833d07c6039c396818d076e134c38542c1873e076c2ba832b0322049c19e85c10da60b041318e5e87cf12e40b842f38aea076a049c1db0aea13642648093011e064409385bf08ba0f8a0edc12705e6132426c81db04a622c41f385c50e9e16fa458c321065e0bcc0ed8309024e232c45888bb11ba399e1458e6698a3054c6284eff8dce18d277bc6190c690bce34582f29db31d442e04ed7898e452a75ec32b1da10bce17986d70d420cf431c844b05610bce1cf835f02ca0adc89c844b073e0d7c08b8ccf028e0cf472f82631d7a0bcc03489930996134c05d818d04213af61cf835f02ce0cf475e8e5e9d1f056c74791569d7b333c1cf835f0c6e1c2c26584c3104e290c0734ead81ce0f8c034818d09a63bf22cac7a90b2a0f8a5b5c0db019e11246b783e28b2b2dac2ca818c9cd31b9421490d49c4719447f14bcb884a1b9c14e90d48893109c224872d07c52ece1258ba9823e05c25c0c6a102ca0d7a5bbc11f03dd07960f790df03c9263e1af86a701fd1c2e14d829f13250ed68988c4e828f108c1da839f16ee1c2c7928cb9131e00940a349c5a2ae1aec5e5498f97020ed41cf84231e4a32e44e2845f0d460d7c14486ab10be203471189930d160e7c22f833d05620c240938ba91766263c48689bb1ccf1afc7ff4bcb9d1e1baa5d9c92b0d761bac439887b1d921ed48ab88f912121e8c4874ba98ea60cf415882790aea18e25c0c39f08463c9465c89c508be2ddc38582f304292d865b0822f17012dde7348cce950f1c645434b6b97522d845bb81b116d52ea65d48bcb035a2eca5d4c1af03722ea24e2c23f04961c2e75684230e162714733470b899a134c3854ead873e108c1af8e698d463c9272bce571bbe19cc6ec4e578cf219d47054821827e0e5c4104e498ada1f0c2b141478846388c11f8215028e117c03480c7006201240b84e2384c639a24c9c123132537f63d682309bf713f4413470b898a1c2a6fbc4e3104d37c62aa90b8826b016427a81349bab13c44cd8fcc9b7313c40f98cb5015e0044794878095c31eec3e682db15c11cce328841f0dda3a643994d9585ea026a6b6c4c71f0521963cb87bb223d))) (q (q (ReplayFast.packedGroup 6 0x112604083f307ba0fc41f787491436289c5148a2b0d761bdc20e844910e63b2439787a30c9a28645e58a2288931bac51343e38d761baa1bfc28d22ad056e5938b25049621cc0ad424784ea020a054c7490ea2020422a82570ae2172404183ef07e20f741f983bf086e05441f182750aea174c123837f089219ec0b9844d15462aa454e80a91555113633d8173089a2bd457b8ad502b61fa476a444d8cf605cc2268ad715fe2c04054c0a91fc23b52226c67b02e60c3435280a91116113443b815b15b11a963528ac881531b14054444d9116221443b87e502b63b545814449944e287c5148a1b140a1afc226437f9ab6335473a8dae848f0e7c12b83e30ba615d404083f307de1d443a48455010609d413d81710ad615c41f883dd077e02ac05e84c5048e062c31b8bcb06fe356c6d78d8f032611221bfc6c906fe2bcc551830d157d0dfe1bf8aa9153a2a6c5558aa70d8a1074711437f86fe2b1c4108a8286ff0c3457e8ad715fe2c0435f841d06fd1b2657c8ac1061a2a92357c5750c6d1a965e58636847f08fc674455787ce33142ab8ca48cf71e4c26d8cbb1956064c66445cd996e33a40cf8ca48b2b165474f8d4c8b2b06640d58d4481070f8c04144db89b639cc65044db8356066464f435d833e32ca041c39f04a605c403e8083200a0d7426d8080896f415c25b44db8c6a1b9c1f7833d088e0b040c240a981523e9c3798adc889b1bdc1cb905887cf0f9c6b381a71b7d0f9e0d781b51a990f8e1ac808087570d640b8435d824602041cf835907cd048e22b8080822f02041ae811702460fbc1ee83f3067a1b9c5e590d505360eac1f1870d12ba1c2c47a88c087c7136c81743ab89b2134c01842f38c7238bc31742e981d601f405d42a9829203fc2948576847f0eac6df41b79cfa3542049c5290ab102061cf809301020ddc129845e828f108483140a9879612da00cc8d7003200c2053c8c7119200c2040c0a90102029c0db823f081e0dec45d8e690126051c093833d05e6113434883e308b61d34174859514e209d41544595824e1a4417483e30d7e29a453181ed04ea2254506887702b5113604982f30e9e3a6c0548081014e06dc11f842706f622ec7348147067a113422d86d3024e059c07780e50a0a21bc375899310fa20dc2e68599096a15dc2b186af0e5114d63288fae889b06dc11f80a90102029c734814711760bcc20780931496289c53e86fb04de094c3a682a887c71af43648a6685e7024c04082d105e50dfe1a784d110e50bce09381b7015202040538a1f047e103c7348211049b1afc3628a7a84973b240f64211945228ac5138d3120c5029e1259070810302a445888bb1cd2051c093808f014e13a4126824b1102333c08f837f0d4e1ae403985d31de640142698081042209ac04485770ac611ec17983e3112e2b640f68b0287c7201c24a8aee85e71bac43d8807092a0bca1b0c39705160aaa179c6eb10f61ed4550839705560a2c55e408180ca0204870424d84a6029c093824d0e9a3b62126c0a7117606dc05488b109d20bcc768824d024e08fc2078e69028e174c5228a6f04de1bec226424d814e16640db823f081e22ec7348093028e049c2e490c30b820404768825304f209bc3a6824d141228341f18a12849b09341b08479149629f437d82a888f30e5c569436190ea207429a42f18a0a03b2126ca3314d2299c5328a63072e1af439940a7836e08fc213840f06f622ec7348093028e049c19e80a70da62204394845b0e9a1bc41b082e905e228cc5348a6714ca28340f6828b072e0c341268894889b29bc51a8a6114da29ac50786bf0ca2436c1a742f1814e1b4c44087290de21d3419e823f06f6116c0db8427081e22ec7348093028e0ba41b083e3055329f451c8a75142607b4328828b061a225433d82f10f66141405682a900e603b21f1c6bf0dd621cc43d8ec90f6a07b451e8a17124e0a2c8ab43618da622043948045024e11e4137808701561304271881f01da21bc1b042e9949e292c398889510ee3ed40ad8a4704ea2822053c0a702ce0cf411f837b08b6029c09180a905d206dc21388bb1cd2024c0a383e30899135e6fc8c67092637b2226c12705d211e409e8e0d0e3229ec5268a7f14e61a947da43e3824e11e413c80ab09c603b443784e3098e13047638361846604f45c08e08814f02a419e823f06f6116c17481b7117622c4179839f02e201cc1af86b9014e40145028a270dd60e5c43d87b505560a2c50c42f3873e05c4039835f0d7201140479005015609ac03e8211117a237c459828b0dd60e5c84642e9823e07a2054c23f084e051c09380a9098e135c0c5818f04962204667811f0dae3bcc80282bd1c5902a611f84270126051c17484c50316063c667837f0dae02a416882f2815302a4179c2bb1c590ba611f8427117639a40498147024e10dc174824b1102333c08f837f0d4e1b5c1b0875305e62ddc80284b905e600fc2bb80bd057a01f406a8e2d0502063c26685631c921804377867107c6397468f86ff1a7d0f8e1f1844d1b6237ac6f385cb05d62b0a226c2d9157e2b242d08ac287c719c42ca436185d2047c1258ccf0dae1d442ba90050c710bce2c985bc85d30ba43a8836105d219c445d8147047e109c0c584cd030e008405d839f0e5a0d7c36b86b9024e03f42cb837b067a2b442c98e9b036e) (ReplayFast.packedGroup 6 0xe4c3fd8877104a1a523ebc4b10e491e867f4809a8d2b157434a86ec837741940dd87a10fd51f5677580ba8fa73abc2ed87d319891b2e36587d48fa7064c65b41db8286076a3cdca5f05c213dc79f477185b22d2c0028001058638cc41c4765808220b23b1c6e90af91cce4478a5d0a8a21aa396c25d215d1c2e2c887010b891bfe22b8216868305942a7834081fb19e407e46fb8296158a37cc0991b563f322a1c54307163d1a377c6e90dce121a2edc5db0337066c0da8da68bb706cc09e81a70336361c37785470bb51bbe0cd8d9a8d930e7c5d446c5828610d471746af874a15f2352c1dd20651a661cd83a10505197e2fd895c8c7b0b4c40f46298986132c4134617871a24422e0c4d508de11b426585fb0c3a2f3c35b45b38da60d7a2d8c4ed09263dc22cbc28b061a455a138c2910ca609c22a9c427042914f6145830b054d117622e8758824b13c41758843000a000409282c28a6f391c42788570efe3c5c72780010131136607b89c8897b02e432f44b78bfa12bc3ca447980de185c3e144078a06101a226c2730c5d084633b821088933afc30788d4888719d47b2441b8cf2015a20ac4df1739101e2db85b30b763c321f9c5530b61055e49080988207040c0ab87631e950d2e1e9810706950fb61c9821d08290f8e1138f9a85d30ba407743b9872608ac7cc8ad2875709441b9c0a303dd05360a68fe686cf0fb41dc434b8d8a0d2c3eb87651016223429b86990e350d861a18be2869313dc408434393f62f021a0c4af19dd099e2b7875a849b444476e88e4848f166c57440718d1601c20e8c49d13dd02a677d8e311c8d01c6344807081270b8427b903680e32fe412682a30cfa19c401986230c5218b415d8071015227bc04982471ea22cd2049cb9103a2024a123c6711e063d445ca84bd16bd02a605482471e0603a2123cbbb17d22e1427782e100a240da054cb5d16762ccc1708f63180501c6338867d049a188c314862d057602a41b9803305460dd4123808f008a40941a48d0704ce02fc0384267808a023c1a0833f067a0d0c133894712b6261c0518e89078e029a1a4c46b13de2c6c0278bbb17d22e142778367206d091e04989ef16de3d9c3b9877f17762fa45a18a5f170902a612686710c4618a431682bb00660864151833d1e06013481280e913de02a416883bf06c200e4283870f048e0644124834886c32cc45b9803700f50d2601c8f671dbe141c3bd86c31dca0c5418c84130ee2110c7cd87fb0fea3adc2f883490bc62c42054c0a916c9015e277884f0fc21b7c42b843d0efe0b8442a8e4f062e411420b88a500ae1be43cd42a989de1b7c3bf82e110aa393c18b90450de6105c02b879a8527407413dc5e304db21243f985f0849b10e45f14247867e0cf422b8406805300a4221421180b213d4170903682e717bc0adc6431d9a20e2092ce331fe102160428bd8824713c481b40ff89e22d2a07ed1610c8502a65df80891675024e5a18b6f17b22f4c044c493006a4332041c7d30c9102063ff801709322fb4263863d08e611d429282d480fb020403e839f02460eaa03ec16b0152020c04083ef07e20f741f9808906b201f407e8093099213645208869116903f613a83590dae0efc01684c309a6290412b818d0cf6091c46688df11c2230c459824d08f2168425b409380fa0e7c0408359010609ec1368089088e115405483ef07e20f741f983bf006209b413a86d7067a17f42fa84b9024a024c3a991390c6e39a430880ff055203f40648e57144903f607e86b70b2e0f8a07fc0730dae0cf414980ff0192085207fc5570b8214f407f86b702e61bc472b8ac5154e2b5c57e841920de0d82049c5ef0c361a2433e809302b504965e586370e8e1a2407580b9024a155c2e0853d20ba03fa092ca271452286c4fc86bb08360842049cb7117622e4c5ed8beb034e3652044c08107de0fc401d80ab098601f409287a9011e020c36b83591dfa024c040835907de0fc401d80ab07ba01f4041808f09863bf42628089017a111c054857702920f8e10a818a85270a4c33d80ff0a7a1702149c0fd0316165c89c86d7067a3d640ad425788da11a426185c30ab1091e46988d11df9056e19e90d505260a8208bc70d12b902a62b8808107de0f743a480a907c6112408b85a7048e056c3738aa315ee2bd456a8af119c21074326906910e5056e12380a907c6045c2d384490e920204223857107de0f7486a828902b601cc12b42ad99c20e5c74b425795462bdc57a8ad519c20e5c379841d10e621ec76487b50e5e19d4156415b8102095c1cf83aa822f02042b8808307e6045c0ad82751565056e04083f30ae2045c1ee8b150e92056a08bc08107de0f741f98adb0e92045c04083f307de2c1208bc4490102111c04183bf083a1bec1258873089a1cbc44987e71daa045c13a87510d5d045e1f180a9033e06643a487510102111c22a8257073e0cf43738e2f21aa0a7c08b81711aae15d4159444d81020fcc328864d089a11e45868bcb16551136041808107e60e7c2268275156d113619e8bcb1c5e2aba224c3e301521d243a8857101020f741f9844d089221cc76486a50b4e2cbc0f68b168d4b2c8c0f68b12889b2cb42d38b1e889302042b883f30ea21bac35f86bb16410f8e04083f10ea20fcc1ee83ef0e92286c2248a7514f229dc125887307c5)) (q (ReplayFast.packedGroup 6 0x2432407c9151259108e4bb894507a623121efc3df08451dd6485890d11f6240c459877506951fee45988c50622236a3fbc24f142d045e1b881168f671ecc47e88ff144623ea3d9c7b312ea25ac73389348f67286c1c782a70f5e1ecc76487fb1266203c4ab47e592ea25ac4b688e70eea3aca3d1c30d062224d2384c90312d60c2c49c46d389aa11bc265846b0fd6353c33591168d8b11bc23683750702168a2f6c6e70bda1d8a348c4570279108e1f080aa83d30e8c3f481210846045c11c854903d1117e3748576852f18e414b862e88831c644a6442588de11b44b343b9804a43da1d7c32b0fd2007c012824f01460c9c04680ee872709d431b437b87f63eaa1b3ce8912a90c96384885f08560c943fa418388da11ac80141298d9e22c2053c98912d2261c1c9802f003e0094016822b044a029c47584351d6a21fc3fe86c512b61c240c1411d92d225fc4c38393005e007c012802d0eae04741158225045a029c475889d11020d9c4a3894912b63a44407411d9316105c4c38393088a1fdc76487fb10ee261c34886ec805301c44b4897f1316105c4c3875707260474094889d045a00a2094c97f131611bc017801f08da0094016812912f628542b480a712fa08ac1f6813d11d6168c11e8bb882530e4c20b802f003e00940168ad3077221cc43f80a71d921ff47d1822511d60d9c493411d930e0e4c038846d08d604a41bd897b15a621cc18283af1102251c1e0895b06ce23ac418811d12f90ebe1df84d3098600bc00f8025005a029c2df83cd0786251c4ad86d30d8d0dee1df802f003e00940168a15024e029c1e68946825311bc017801f08da0094016857f0da21d8c35b870312b60f041e189470252029a19fc46f08d6192c326876f130509c6236846b06da158a12cc987130a262c017801f004a00b41388969065e09643a783a113121aec37986ed10e621d43f28ec910061e8c49b842508be0efc38d891b07360f7c1fa895b1326029c20e819f075d09c64c38985131611bc23684370eaa3ad4439887f1cfe3b243fe8441077e27e44ad833f0e0609c44a386d30d6e0dec406427193f2256c38183bf13161354017801f004a132c01683cd014e246c2dc8667014219ac49b8981052e09c44c149f98782251c137891a8883105c220830f126e246c333892783da256a1e7c63f13010ef621b89850e1e33844fc875510fe1ff41de895b0e12249c4a383cf1d1528ce4c387510e961d144b48989131628361c986bb141928ae46f83cd12a5259e19e86d30d6d24ce4b089670a6a24ca4abc95712a1289e36988b10eb1255e4ab846f08d614d439789310c9619343b7894e94470f0409e4a1f8cce25824a4ca151e961bb435f89489437105c20889668b770e4c7594129825216ea50bc469003e11b40168ea10ab128560908a138da216ea4b2c6d1116116ee234846d0b761562328c65112ca26e2328c6510ca626b2506c6ed10e63b247804a098b361f324fdc59b0f7d006600c88e0934b19cc66c46c18d820d32434c801202520464db8951079e25ca1f4c75507d221a4408494d93f618fc4d28e89129927ee4a88e8913690066017801f004a00b400c863f11b5249e237846d067a459a48ac919079e2452434c92710d127e63728754852f11bc2358296869b0e341a6423989a600b40c782390319159e237846d0dd21adc2b386da9393194c7d748d388da11ac37d4413925a234c494438788260e4c1c340fb82e207a40a180fa9327261c4ad89470792185a2a9c1430aa5259632789b2924f0f3c1e28942877b0e3c20883c507791b1620883c50881045e21481168a7b0e9436244bd871e14f2192c325097924862fa8e3a8a7717f429d44f989f2446217dc04320cd0abe17d82ae8ecb01bc81e44ad895a1d9223cc4ff08f102d605a8e6c922319cc83d47d9898a3612084c037021108be10c822e8a4314843ec467b831a19ea47ac51701dd16de234846d025216dc47a411789aa134c1bd8423022d1b2e14683c10d950fa61f4885e848310d412090ee91eb1b642ac48e591ca176c66d819d196d23966af8d4503423292463c469118d235e0c884c308d240cc0cd447d88fa26b2442c02f003e1b3c44248d589aa132c212914091a718fc49148d18986007c19580aa918f066c2ea87d28b9b007c016812b0ae204ca0cdc19b0b9923068ae8df89177007c0128e788e631cc417582db1a3522d612180ba91631b9437e895c914b11a4639846908d6381c2498e00912f068c6c9489389ea1dc2432ca8d03e621943c047f589a61fd2446c8d908fa233a445c67720110a5e14b8618910b1b4c141487d897203ba435c959118a0f1c137894490d325141e48958907324641e08914905b245448b83c9125920860b683a6902325dc4aa83c112c9202e71c8efa900f01948a2447189ca151c23847f5805a06241f4818e8a5f21747ba8ff683ff07fc07d419b83363ac46b34489802e006c2af852f099a1222398cddf05b234ba348c6910e61024e33a809305c2000472c435d83360d7466a4239884e08e422f47eb884a0c843f4c2531a9d1f9e16787a880af19d402b91108d8f1c0c39441598732056456946b587e23a321dec3110881060e0c183bc8d2b1ad4363423b847602e4075434b8b4e0d2a1b3c183085a0d9a193c3a1064e117a1cdc39b07de117a1f6c13f07da) (ReplayFast.packedGroup 6 0x261c35f8985020a19340be86eb126621cc4ae8ec90de2045c45887031316256c29a841d126e0cfc3974117930a26241e789890ba6178448d808312f6261c35f827304f224044a38397077a0d2c1a68969119204041b9410792fe0414326898502fa24cc4ae808312f6134c261846913123bcc2d081211c0d04164c386b90dd621d440e887b1012261435c808312f6007c0168105020214e434e851f12fa041c4c4900b12fe15ac08b8130820f1ae436785f1130104160be89850c9a020c4bd8469020e1b3c0828d650cf218e448d83291ab1041e0be8875103a261c35c808312f611a4236846b131206a46b18d650a72402c276851f12fe14344be88130ad6158c400889d026e3ee40ac41058d461aa4237802f003e11b439186cf0b4610944a38107020a232444e82bd050906a6041897b09a6130c77981a9077e073c4a38107020a232444e82bd1235073e4c48117130906a64c48985041a045e36b83ce8107020c4c281170da21b541e78988822f020c4c2817d126606a4234801f08da0094081895d022e16642ac8101039e17242b88987113a0e640f28259011a382463a84ed0a1a18dc409860110d107961cc846f08da1bf43a48e71131225a44ad86bb08220f1437683e310ea232474185b720ea251a0e7c17d08d2382404181a9130a05f4499895d039e25944bf81170b9611a46e0867908ba37720e7c08312fe06a44c2817d1266257408b84691312169446481cf0b9637041278216839f05f40d2c4691c1105f626184cb1f41045e23481170ba6383208bc6b10206020c4c284d5098611a4265851d022e381c09089650ce619e47078ddb026a207c17c8d2a824311a44a286731c1d045e2a5871d01062624269825708de11b44c3875b0ea61ad473889470d2a256a081c46908d6380a041c46b08d2380c26184cb010615c428e84690206045c51d88bb11a5045e31c86d50c6e130c26585710a3a11ac0d484d308de11a4017801f08da257408b8c4d0ede0df41b583771b6e01f409081671286156412b87531ce205f40d283f504f90696129802d03d2034c0f2417d84a6130c0ed8553039e031c0f4412184a62574269846f08da0094265802d02e204840be80bb03b614cc0c68ee31ce21d4a0bec0ed11a2039a081c4c30996020c2b8851d010e234c2b481a908de11a4081849302fa0a5c08b895d1d4a1b442a888a50eb630cc12986a1189d045e237846d09961cd408b894482fb11a436a861f12ba0adc23e89571cad040e26184cb010615c428e808711a615a40d48469020625740be89570c3e0adc72b847c82fb130c26580830ae2147404388d30352040c4ae846f08da0a5c4a48735022f207c2d187eb0eb1040e2b886d10daa15443ad82531271020e261802f003e132c1dc851d115a15f446980830da21b5436c85490eb61d4c3178639114a10a41388e2f026e0a14450863f088226ec4cc895502062382041c4c309960ee428e88ad11a611ac234857d035214c4237846d12ba045c38785a312ca250c381871d09ae1d6408088a5010631c40be8639034a01d448588f70d8209e447d41a5915222643608279113505f621b846909960a8c1d0832f047237646cb8587034a16b441788291dca2ba4189863d1c15020e26184cb0772147445681a911a6257423584690afa045c38e88a512ca1d64236846f0b46135c387849309da020c1978c5b0cf22bb44948c4f04de1fda041c469086e132c31c85ef02fa207c169832118b619e4041417d8c6e11bc234846b18ee31343b78673051224244da893f05b63a3a08bc1a90986132c28e88d312ba11ac237846d0eb61d4c0be81171ce20a5c356882d0c6d234e234846b1a0e2f62416c32f08d20094265846b11a609cc13a882d1e56135c05d845701d905f6236846b128a05f44ae495789aa132c39a861f0cc9252614b89458e6a292249cc46917b224e44a1c46908da1b442ac871d12b924e62348dbd1aca2f64261846f08261a847038d4711421d6a350c4130b3206ac3ad837300310ee6234846d0bc2174c2ee83b90ab21b4436a86a1115b009443346a188d21a843b1c49318e91a862348d651b7a31c40aa863e877311a42ee8e0908d2124c1dc8c7483531354234846d004a132c23586e90dce1a845eb8fdb0c9a2fac0d48559115a1d8c2ee8bdb09262d1c73782bf177a19dc23ec47d132122b6234846d0d4206a42ac864d08d62f5c26184cb0ae2059c28e888d968e124c5ed41a98c9a11a42358bd70dca1b9c37485d30a96442c3a9876314262e4c3938253111a2f140d48bb08c7f18fc456464d930a135423484cb0dce1b947ed8983131619345f5493388d22f6433c8360914f0c2c49f437f92120dfc4d6487d8986132c413887c91430cac1fa8faa82070e64114810286e70fd41b9463f914e18fc45046f3882624ac30e892d122624e4497891d11321bcc4998534927326e44c688a7135a1bcc4e489339d320c72493c36d1e690f7e261801f07bd245646f88c5117e21dc74443c392e20f0c4af490381460a0247ec8db11660c3445e47e588d211b4363855910ee1f92473c02f003e0a022dcc5b908020eaa461c877027920e641c8916910310047d543c790be3ddc43b894512b20f1c462487790ee22fc1e1894290ef0f341e088c28df728ac4ba457988da11ac2bc86fb04b520c64db89770622))))) (q (q (q (ReplayFast.packedGroup 6 0x24644ac80a31cc6230208bc46917b601c4237846d022e1cfc3a685a31bf210fc47f89791232188c051897110d6194c3338934822f11ac2348dff18e213cc338811d022e37e208ec46918e2134c261843f06321f1c3e48ecb0eda1744703812702aa0472093c46b08d237fc638805309a6130c03b8037023b0c8c6b2411788d611a46ff80530986118476086a51526381c6b28d97006e05542c38f5700ed029e08280870432020c34480a68053041404382190106141401480a78d1603ba014c0a7020a021c04184d30986045c08e812712fe00a42e5817d0b86028c48d411d88d211ac33e8e05092631da053c505020a020c053868b02b1029e0418127039e047439f80a6839f020c23483311bb9029e093897f010e029c0e7411789de021c041867108c2045c287881510321f34772812712fe172c014898903c6261a014c0830e7e1d3401441e3810e020c33886f50d761bac43988751d92200c38d843f18d225a416f874720c6262a093ca330105045e082846908d6045c63a4105810e020c038867108d211ac344868b0cfa08cc5f28e031c123774708812719d602f469682e110ba2cfc3c38e0d1dca174c8248c69020a078c09e4127810619c426984c308d200bc00f80250576219c87b8d6922f2069c01c8edf1c1a141c2f785d30e1e0a0c14085c30b7a0fec09341ef83c629020f2c5cb1ba9076e20d8642839f262c4c48987141a25a20c1c4931825021e0418469010e1a247044087839e021c23480830cfa38443458ddd08d6380c2ad84d3005a060c52c8c7504a6092411e8165092625a40c488c91ad223ac4c38d9b033a0fb20e7c087010619c4234846b1c0613b4345867d1bba38440c18c7509261fc20c1c46901a2031445d8ceb1a5a0a8c049417d88d219f4707410788d219f46ef410589a6130c2e189430ad9020e082817d020e020c2b58025034a060c234886718e9060e234846b022f124c70140fb88d236f433c8dac810f11a46e04083820e03ec3a48741010615ec0be81170ba617840828469004a132c2358087114a060c0e781db0c7207940f780a301ce02ec0a186c907d20b2426b41ef86121d243a085d30bc2134c237846908da0094265802d03de039c05d8241031a39c436b85cd0aae22fc47088c511be0e1c45e41ef88d211ac166827909ae217c0f4c877084507960778159014620c438485a70ff5076e26a84d3004a132c016832901de03b405180bb0a7a09043348d9f0319073e0c180fb08de11ac714844d0c6d060e082817d020e021c07d87490e82020c2bd85e108de11a4236846b030638a43178393101e135c2fd8e710809060e3a484c3003e0094265818306123cbc07780ed074a02ac05d8143048207140b8418382b20adc199415988d211ac62d8dd90926375a043c10701f61d24041857b08de11ac04386371c5205640c191271e5e04820c1c0830af6021c74e827902b211ac23780fb010615ec04386371c52059c03981070e921d042e985e102fa11a40e787f503b60484069855703ce060c45941db89960c240d482e901461dd20e7c46b08de03ec041857b010e18dc7148161020e1d24372817d022e178423484351e42085415980c7024206a472b890883531e8c453897282b311ac23780fb010615ec04386371c523a740b3816100e6041c3a487410ba617842698469005a3c640ac83ab0eea060c2ab83b7017a06340c4842f0429060e47e88e111be1aac1564159901e04f207dc0830af603ec0439139010615ec07d816702de021c0ac817d022e041c2e985e108de11b42d186390b661d3c2698469005a1b3c3638f9d0b7206341db891481f70564041857b02fa045c083810508de11b407d816902ba060c0e785a30d9e073c4ae86f108d611a43a785d30bc2134c01684d70d8e06a42e6818d04f20edc45c41a982ba05a401284cb023e20e40d48273014610c407380ef03d60c243c882890f65073e234846b111a2f5a0c1c4d509960a5c7ed81828353134c41c80a31f09060e0be8117020e178426a84cb052e0bcc3358f0705ee03b207dc46b08d205f4082810702b21d3c041857b022e174c2f084d30306135c0d4836d06f2050c2d981cf101a03ea0e7c4d308d200b437d8189076e231445788cf0b7623320d4c10508d611a40be81070bc2045c041857b02b2060c26b874f0ba61354017801f099605c4802836b073e18e462686cf0cd609f421885b90fc9060e237846d0b461b141b7817082b3020c2bd817d022e041c2f084d509a6130c017801f0eaa05640c1832f01de03b40d490050702249c167903307c20fc4386865f050906a600f8025099600b40ae807d02661b340d481db0fd602ea0c1c46b02fa0564041857b0eaa0e8c08b81070bc2007c01691390c72060c626837d06ee05c403e813303520ebc7ce41a988aa0774077418389aa134c265866b06421fac07783df0e1a197a0acc755010615ec0be8117003e009404391390c6e056430888d5030905660b381070ba61784234818302b238420c1c75508d2034c195845503de155c45c41598eaa058403e8087020e17840be84690da60efc0908e090cee26d44848e8b12a104862348ddc822f0414041846911a622ac51d41078106060a082c0830986132c4bd89850c9a04144c386bf022e1474499895d020e22c4381898b11ba256a08bc08312f6) (q (ReplayFast.packedGroup 6 0x200466f85c71841017619e8a270eb500b627680190052124423483090cf226d44d089ad02ee143c36e8fb50c4a2d044098873121220041cb85c70902308402e805b017e1f6c627840f08760e6c4b94025826615cc0954019805200643138601003200944da892904f200b4484828d12a23d2c43d87b510e63b2473f838d0bde17ec744837f05560c24039807d0e1e192442b843d010625cc0d483c1143d020e30084370e860c5c4dc865113921a5c303407d92a200a4237846d136e20441e483d312c2236c738824f014623d43a9402d8c5600a2012c019005218ac00c860109aa130c23484cb005a009403e84c309960854094407d8cca063a012c019005a00a4184802506420c6c49588f700fa0a3409491570eb21edc2b7857510fe247418e8898804b0c2400c802d0d9e180426a8469099619a4012827906560b241658087010623ec47f88f91e963a24327829110e60f041e68ced1cfe38f41308606810f135430084cb0cd211a44ba89531282193c1068df317d225741e0870312c5020e14691570f5e1edc73f887f1e960d3c49886930c9e181a012c02f004a18041508019005a24ac47b807d12260ccc1cb828d0252193c2cb844b08b224bc10687af070604dc34d402d8052020c184802d0a0a145c3ad8321065624ac47b8913072e0a34425402d81061b8430084d508d200bc01284cb126600b43a9875b0dca1154190832b0cd20a84495892d11ee244c72f8ce1072e0a34327885f026e21cc5f3891708321f6a016c08306120064300802d063624ac49688f7051a2712016c0290ade15d426a84cb0cd200b43798749066500b6014856f0ba615d400f802d04f20cac09887551b3e0b247bb83ab03d1020e00c802909aa11a426586291266395c7ed85c080331804053808b010619c4318867108260ca401484d508d20094265802d04de00644998e571fb619947428735217625742b386db04ce15cc1938243029d006620983290052134c234801f005a145c3a9875b085222843f4832702560364121818911ca0062041c0830052049c2f082190cfa0474316808b014e021c09e87190e2e041408b8159102a05f40834159814e00a4045862d010e19f407d8127027a1c5c38c84690bc2086408b88150bae05640be8c771df633b20bececb221e178c2f888450fe620dc43a86eb0b9e265a0acc67d022e20641ab8ee51026029c0148127027a1c64234862d011605f405f8e0f17ba0aa469541278052146407d867d023a18b404580a701de049c0be8159010e1c6409e4087937626a448686bd010d0566014849108d211ac7078def1c0e36fc21f81590b6905f626984c3005e007c2e989030b85049e014851901de11a423584d3027a375c093810718b636b40e781fd0e3235648538dda81f712e4014408b811603ec08ec6010d1605f449440fb814e04f431480fb01161c3c053860100521244235811d0106041c1c481e38a1e329c40a411d89aa11a42658bdb1c1619f433287350e86217c212822312e503ee045870f014e00a407d8519039e049c6fc846b08d200a428c8dff17b618b4038888512ba1c7470385d1163a213c673877f023a21746de80bf1a51073e0148491049903ee04580838c0226d44d089290bc618c435e826f12a2020c7a5408b898611a426586710116192c32780fb031f209c72b40fb8c0203ec0bec3290c6103ee3008913063e18c2045c6010ce211a431886290116395c194831f1256248c4898fb5213e0eea045c0290ce21804053817d0c6218a4045820d09aa00bc00f84cb0cca1cd43348e850e8225944588743084a0a5418f8723031e03ec0b685791f560a120c7c4d308d200b410c80ef01da02e442f818f076e3c6c0e78839123e37e42e58dee839f028c461417d8986132c10a40a7898611bc23684cb014e05f40e781e3041a168c10ac8271265083626a846909963f6c5f541e382fa11bc23686750ce6078c22a820d06c2168a106c02908d22f6c28b910a83c711bc234846d177a2eec2d141cf8e4e0efc269802d136a24a41fe840107d6254446d818d0c2e040446b417d88de11a4236807117ca168a0acc46905b6376a093c0290a3211a43458dd8822f00a4248846908d612ac28784ed1c09029e0538413077e1804318826f129a0d9c4dd40a78d1600bc01280290c5a180409382a109a611a400f84cb005a0a041418b8d06b20d4416783ef06b60f940c6867d022e029c3298731017605643728bbd121e0c2c4bc415980e200a4102887c824f00a431684d3005e007c01682d305020a0c5c68359059e0fbc1ad83e5031a029c33e811780521464338849108d211ac7028d6b19da382c2ed9006814f00a43388491020a13bc05387ca820b00a428c81a4814f11a4038867109aa134c40a88190bae0d5c32d872b0eae1c34463895d01362dc2043c3910bc6020e7fd85f080fb007c89d402981061a2c0538029020a021c0418671098611a4230802f003e11ac33e86891c1637fc6ec84f3022e0a8c03e82cf1d822a4c1408e071b2e17bc2c38ade80fb020c344802908d237640828087014e19f470581170546086433884c3003e37e421f8127015624647ce87511d76249c03e857e824f10fc2698469005a028c16d90a120b61f1c6cb87bb16b2063208ec46917b601c4269846f08da00b43a685a3110a37e44ae843f0e06) (ReplayFast.packedGroup 6 0x377413281ab05b6003a138c4ed0a0a014c2d88815102e1eec3b6807f1c22054c132c5cb1bba35a4576813d059e0992088c93b1c19003e33987dd10320d5c32c8ee5102a1eec2848ecb202a2b8472586451f5a0c5c18a9045000a003c2ce86cb02210466048805f023109b62fe80530b62205c3b6807f1ea232ba134c5090f76099e725810f800a043a132d0151c9617bc12e8a8484c714c400142618f2e1eec88e4259892635a47998d9a84af065c43242538aaa077c33984e909da118c7c685c90a222054765825283f719cc0fd88151d96152c129d0a50b02343a0f7c4e903dd09460ef89aa849f19e44d2424d9e9a1f72124c1e5014d091e0638ddc848717bc09f4241871e391425e412185f2048211dc493029d04de0a881368303006c7b041378a620bea094c30d1575029e6e48181014e1a046e08bcd025104163408638814f060405382bf22e23702081c67300b213b423184ab02fa3e5440a881305de343c3bf88010b063d54082847e814f06040818505014e04dc6068c1d024a31620c0c181026e07e628280ea830336c46e08103030207e462b84b1106a017c0208679006612dc15d85fd0c760abc43390f71c8215c426284c722d617b431a8d37030a197417e820b085a1e4c386809b0e1e1cda106c3150c7a34da0fcc181041a07e468a81251b65006600c870a829b00640a6423980322c6a119c0190e01046e00c811a8447006413442158032137208ac019022900c600c8030841b07e46d981031b82060410a805f106a36bc33984ed21ee08346a54119803212cc02082bb011a17f4810811904c6086e1328ef683f3040c6e08181042a12c441a867909da17f415d86350c0237446e781f9000a1f020fcc67909da1be40fc8098842b312c62c867909da45b42fe8c551ea230b4106c0390a2628840fcc507048e1dca0ddc4b30bfa43420bcc7bb1d9619140bc87cd05860b1c2cf82d7037507a633c9008839f0b4c88d41a9807a450a0abc5d70f76055a0c7c505031e03aa0d2c2bb1d39063e02f90f6830304dc66541478cee051a0bed16f095505666a387d90e3a3a942df414f9e923dd4255414785c23e5209fc601213104e62768feb107d04de6e08b83025104ce0c090848257216c82841298206315a093c0190a8a1394281809108ea11cc2fb840707e6150a090c6e7099d04762748df0822f164c1d8854715a21c842e241039b8245cc0814105827e07e43d288250ab9040e6d886791b9204148b6810282273b442aa81df1ebe223a086c5e304da3e22081c10d0926040c8668cc4821b13b4249810d175e2eac7cb8ec102ee20544098db50c063b2c40086431f723ec436187130be220f43b385231a1d0436276849308c62ebc5d581079f2e05dc40a88131d961eec40086450c861f347c48fb90dea1b0c2f190ac820b041403987a6820b372449d81051b6102be05781fa820b36fc082864b09da118c5d78bab0cf23e5c0bb88151d961eec3e686450c863e242c285830e2a178c52941058cf236fc0fd881310323b9440a87bb1d96118c6e190950ba20b6c16286451b0e36d418b83a90e1e0b3c0e58408820700d466240fb8afe01742be40af80a213c440988170efe1db405880af1fb2396c17382e3027209fa053c0c718a23162045c663220d021e19c833b0eb9020e41a8d2c80fb086c1128221043a270a02ec6d51e29016e250902919e212b430f8569093500be33a879a8007044c001810c805b0fdc168402980320a6c14f8030803f12747fe4019805200b43108469005a00a428c8671003212442358925065a007c6eb8dd909da05dc2878c5b102620042e384811a36000405e90cd19a1007e00c89af00ba26c435d802d005218b448383970dba11a428c86710922134c261846b00fa10dc3a88747132a26cc00f88d90b8616947008e0717ba13b4287881910263b94400831709021bb4145841f00b61f8a00fc747136626c435d8925065a00a43168907072e00bc00f86ed10e63b240a388ef1a4a189c34c407d803226bc02e89b10d7600b4492832d005218b44838971061624f403e8745064a26544af83c50dee0d3c43a908f1006253c38d85a506f6236203ec01912e226c44d7802913661d5c20b8575114601f411383d11f3501f601485751146249419685190ce21244234846b11b2028c128823b11de08846de8dbb209e331202ec02d0032249419689af005218b448383970c4e1cfc3a6874b133a26cc4ca839110fe1ff402e888111b101764b8841704563e8c22283c30616199c49e402d803200a4016805d0c4a249202ec02d003200a402e861d12490176473802d8c5203ec0d2802d0032040c02e846918e9017666f91291df500b6234846b00520694016801909aa132c02e8ce5014601f433c86731bae381418d832b059a0f1c335407d805200bc00f807c80bb11a401480fb034a00b400c8491005e007c02e88131002337c2e38c131842030462d867900fb26b4312861d050501760d284ed005200b4248850d0a1e172433c805d0242028c014832b059a0f1c3ac405d88d233aa016c1a5003200a4234846b005a01f4195805d0b9212e47018029092211a4276850d1026200466f848118260004769407d805212e401680ef0bc2017422b82d0805b09e408180190052124423484ed01f600b4090832b018201742e4850d1026))) (q (q (ReplayFast.packedGroup 6 0x2f41848252850b13b433c850f10261dfc23d8139014e2a3440a81fb1d961eec3f788191dca09fc05e808284ff00646198c431d8219e423d80a70032064c0d480450cf210fc85b82798546190c1d685ef058e3bc41ea42559e4e07ea09cc1fb1e4e0c2409c80bf04a709fc68641398cf200641298251017e04e4682425381a231d2128c03700a613b42318f970cf2044c40a8813102e05dc476858b0b123b2c40080870eda1b842f186451f7201e43618d4083f724ec7068127812a11ec00180d7012a11ec001812712763772093c12712762e9c05f8d0c83bf075c3f341278b0e13b42318112823b172c05341138cf23ce2083ce7f060a3e2a07ccd5d0033041c00c849109263b4433081df0a9631d40b390c704a10066083894b020e077c2748a43050a3644142801901f2141403980ed006611ec053810709d21a9409e804309da118c0fd8deb1bba2f0c093811320d615d42c0811c81f30a141b0810701ae37745e1825480330a1408384e9003202f406980f91742346a07cc1070032034c14284e9050e1a9409e847b014e095c6c84019850e00cc14281071da2077c2748043011e0a242aa888f0516030459e825318ca140c00c827901f20b52145c10703be13a42828a4301d90a2608381df09d2290c62d428781a2035c1428c6284ab044c12a8732850b13b433c850f102a3b2c33c810709da118c3e685810a964292141c2cd03ba1ea2140cba71bb509fe5d38d8c84fb432c7ae4107812a11ec00180d1012a11ec00180d7020d058e5d38ddc820f3b6c6ee8edb18ea041c0b181738c9609a2083c1631db6041c0b98137892631ca083c137020d09b65d38c6082c7058c136809508f6000c76d80d118ed058e0b1809508f609ce06b800282c709b476d809508f6000c139816304fe02fc13e427f84fe034462d427f8ce613b4231885d0f021dfc76588131f9a2824322427d81a209920b1c09508f6000c13880bf02c509c610c810282c712ac40a8ecb08c605f404a847b00063b6c33985d11842058c13842739db63832136c09508f6000c06b8edb04da383c1348dea84db025423d8003017e124c04a847b0006086413681650206118c249817d0956205476586730ba209c6686905f1a4109b669584930956204c3bf8a5f1bb509a60868f96801f014c01b8155001e01fa132c493184106a66af81fd18cd04468588d9a8007029c00181110352086c13282bb0bfa12cc082850501d613b402f82af0bfa12cc81082bb007e172c0198f5104d21f5c26d81510ae245ac2f68671030a40d417e881b03e237f2134c5fd0966408415d803f00660abc02f87d70ae205bc2f68185016a0bf2132c003022233aa126c0ad03f1086e05381a90b96000c08884ed043616c47b88c13092217f47e69175181d086e001811119d6204c400821b049a180466f8c16849b0adc3408bc88437000c0888ceb182e205c3b681a90006044432580a700a601fc892810d194506a60018cfb0223086c069821b0222029c0d4893b0d020b2c12681b104ca1c6415b881510261fbc431877f0bde1ef480082d3068a0f6c199424d849a09962d88c74849b093415b86810596016402284ed08c6205440988170f9a1dfc3b685810f7a3d5416981f106663df413281cb031606241ee908284cb319c03f8d5e849b01646dc824d0b62310a126c2b7059601646dc88130efe1ef416991271b25086e08880a70352172c10d8dd504772e0c6ee421b927601646dc84ed08c6086c40a8813102e1f343bf876d133616047aa81f118b601fc6c68f7d1ab1086e2e584ed0b623f3462d41a9835224ec0608d2c835324ec053811103521d8c2e584ed08c602f468d8fcd102a1f347b4821a821b19e408641a98222029c2768f71102a118c0d487cd1ed2377410dc8151d9619e457686450b3e366c05e8d210cfa0b3c0e58a24835306a433c8ddc83530444053864b09da3dc463a810d902a3b2c32186450e2a204c40088150f76043466f4173974e37a209bc4931a5602f463941078c9613b42318be117ba31cc6ed8679020d003e3c689048007029c007813702e6000c0d485cb049a029c2e5804d04da17f460c84b3057608ec1328ce3059239ac160821a84cb12cc2fe82bb09da3d0c571423b9baa33620d4c00302e6141467e85fd029e124c60a82bb22f603aa001c173009a141464c8c9d0b961f742fe88151e0a14240d48c0909660aec8108531090a324c07582870592323479e801d035602341a28151000506a62fe867303fa3d446464173992a33a467f85cb049904de053893b026e05cc2e5824d1c2105ce09b8e21035205cc0698dda82e70aec339805909da2174170878706ae2e6c3008173213106a611d8c72826f34ac69781370576034c27684631222343468d8aed1a420b3c0e581a906061cc468281ab143106a60e282cf035104de33984ed0b961f7440d87ad102e1db440a8f0508c624441788c211a1a014c03f8d05038a290c2628f7d03e2099409b8d2084cb0adc7658f3b20f217bc0a886410f9a167c11841378362121409b8230801f029c282800f04d2172c675827119fe054c3ee8815009a335c60b85fd0966017c08c82bb20421c941328cac84e333ac02985b1102e1db403f9125195909a60078cfa84cb14c40a88268801f029c088893b09da14141388e1102a6172c3ee88150f76) (ReplayFast.packedGroup 6 0x3fe48268d10825f17f472084c9057600fc7748c6d22d618d487380290cfa186207cc0a70b9614142fe8e4109920aec21c88351a7a0aec77f803f00be219c774816102de31b405a863521ce00a430c40af8bfa0aec41a849100e63fbc0968d768107000c23d8083015e2f046ac8bbd036a176c0d981a7025e376a057c0af00ff01fc00140af8106000c23d80af1ab2346c0d380c5014d02be0418003015e05cc0628b871a0a2e142ed81b301f234820b9c083000619e400784ed0a0a11ec05380330fa6069c6828b9300be0aec433816102de02d46b582db02ae1f1c40a831704563f3205acf07016a19b2057c003001e155c0628d05036a34aa041cddd015e377423d801909da000c0bb8173001e020c2488073025a19e404d85d7102a3f343bd803f00be0aec04685c91dba05840b78e1117ca0abc02f8033057600fc2828f07030a19b421a8ee7149105de00184ed029e37720b9c173018a34b20b9c00309da11ec0538ddd0cf2269c706414f8cf21e8209ac0dd014d04be09e80f9014d04b633b82db01361dec77283570ec20c5482290510cb63eb47db824b0f5d041615a85fd09660412089c2bb22d5040e2a78167025d03e61018063857600fc25c816b10ce3f4c031844f06a22082057cdc50005018638e8ef2800702bc23d80610432000a057c00f22da33aa03dc2e71f6501860308103001e1a1415b916b19d501860078cd700c2087c23d80a700f6003c00c8c1280c301ec0078cd100f6003c64a806100f611ec05385d50206003c1578b7116de02bc6528165009223c40ea854b025a0d5413e8021106502be081850302263e5c40b876d10323b9433c8053092601ec030847b014e003c01b825100f232dc0a882010efa070c12d8021086e3cdc715407ba2da0186007806119d203e4086807a80c301ec03084930206013431d85fd095e12dc7a884750a7e15345d38493001e2f045b48b6316ce328c35b8037015e131c26086710e6a04d2030c47b014e003c03080191829018603d847b014e003c0868c0f003300fc15d816b0972023403084b902d6006428541398bde432203dc1130206192c007807b19a209a4674407b8226040c00785fd095e3d4409c8cd5195619e401b90dd00f504e6081800f02e6335a089c103001e044c60481bb1929044e23d80a7001e4312081c103001e33fa081c47b014e003c08980cb020604e4248849302fe03746094139a2da053c0078c94820711ec0538113019611ec053800f01ba45cc0c1800f1936040c67d411388f6029c0078177022645b40be8cd122da04e20bec00f03063344007818b00a6051c64a4113801e33ac0bb8113092612440be85fd009a11dc23d816b0a7e219c030878a82fb003c6048c15021a303a089c00f02ee044c0be8cd504e232420bec4ab10261dfc007885d1929044e0bb800f03c6062c2598113029e3242089c4ab10261dfc40a8ecb001e093c276846310ba32640be85d1191e324c0e0830302260b6c322859f1461078e0078cd7001e05dc02981471935062e0078c090a5e303a0bbc00f19d645b40078177092643120bbc00f19d603140078b7b001e093c23184ed03c605dc3008cfb0bfa013425784b708ea131426390b509562054765824f02fa17445be8cbd027a34dc10081c10766062a0f1c4ab102a1eec7658c15181e05f42e88c0b182208040e08ae105b616040f182c483d3161c5ba41e38752062a0dfca87027906a6353900282c710dc3ad413f8e1e1bfa09cc677001e2db42768c9510ba076c17082110f0e17bc1518357027e196209bc9fb0c89049e2768493006a07a207cc00f19ad01fe2768770801f11ec03f80f9024e011416580c101ae410406980a7001e124c13282571885049e07c807f008e0b2c820917f001d03e607c8ddd026e049a07cc0f9017a01fc07c80d1106a34b403f847b1d82029c09c82551b3504e603f81cd0b2619e427481390b861c3c767883e827317246ea40f981f2049a09bc4910f9e01fa093c93b1bba01fc00781cd0b2613a427685d30b861c3c33c81e280ff049c03f809508f6000c06884911e0604da093c09508f609cc04a847b000602fc03f8127127634aa093c07f12760a0203fc09508f601fc001410d80b213b433c8ae51baa20fc2cd8ece80ff034403f809508f6035c10d407f812a11ec10d807f01f324ec3b1407f9276049c05f81bf02c601fc68d830309da118c33c850f102a3b2c2e88d210e620b3c08986450b3e286203fc64b1a3613b433c850f021a308200cd03f14b1003e007801903520304689401988f607ec0d480d7014e01fc00c8f2704b101fe00781a901a6312200ac4e903b2290a007c1fb04a609fc00a8ec104f201fc007813c80ff00640608d0a802b09fc129813903f63b0409e80f9001f065c02984ed08c603cc0fe807f001e00dc339876b0ed2021c00a8509100204247dc8cdf068e1b8c28f828f0bca181c424868f0b1612fa13fc27f04f203040698c2684ff04e413c8c63017a347a13cc25303f6095e760825584ae04f2129c1a908f6035c05341a983f63c9c6ee813984aa13b433c850f10323b9440a87ef0f763b2c09c81fb04a601cc0d4867908f604e4053825303fa00646a241a99d82011433c847b014e00640d4843f216e065c13c425383f613b433c850f10323b9440a87ef0f763b2c09c827f050a)) (q (ReplayFast.packedGroup 6 0x46404687951ae60544298826680a7387c67c8de717fa2fe40298d3b0ee2224c2758e130c1e068e0408499001f11e400741139126384a029ce1b1b9a411c3bb876d108e384c2fe8113190600d402984af1fde3d441518c971ae5065658e813c831f34ec0c6c4f70ee105e60c68179195d06362ed8cfd033e32fa0c5c2db02ae3c3a0c3c4f71e61060e00190231c22380c4e0815700d61404248885b216506060ab885a82fb157c24341799aee068c6a4417389de222a00dc01b02e5045e372811680c31644030405d8dd201720bbc4ed163105d637287070d6e14ac293857a82e714b40a6c14d0ac505be03284a51ced053e6968dc103e6366a093c065024e12940a7416b89fe11e40b0c6ef029f3b0c7a98382828f006c841410d88f2043209dc13b14ae28441858a36827704ec187830d141504ee5038311145d04ae10582fc824f1ba47f641178da239ea086cf811d86220a083c06f001d03e62e58c56816b01ac71580ee81133d1403682b111d101e6169866e80c729547bc8d86801f0bfc33440038006003c03c867100c63bea03cc0030112003a031c0790bfa000c0078053092613b43b9877710021db43199012801f01e48928079001e45f407c85fd020e45dc001806300f2003c8be8c37007232243398c610132141c3bd8761000613b409580b4820f01e42fe917700f2003c8be80f900c613b423181070bae20543bd8edd0ee604346328673026e1f72083c06300063d9c61d8c2f0ce62c7405a40f980f244940a781070ef63b7423184ed0006018c07c8815001e124403c85fd0c761e5408b8b5318c22d5433c8fcd1a6e19142e4870f1289045e23184ed00c6318c086c77b1dba1dcc33c81371f99041e03180031ece30e207cc5d701323d9c04d8005185e30dc89981b90cf205e2007c14f022e03e402c8063001e041c63081471911041e07c800300c6003c083812518c9041e08680f8801f018c08380f900f2018c001800f102a204c2eb877f0f7a3d540f88161024e026c26c813a824f0b4c16c8343024e05d461f4161902a175c07c806304da018c0018a21021a30ba093d13f0a663e7c26285271fca049a0a7d17300f103e603c917301f1049e16a889e822f45b403c40f980c603e42eb8815020f3f7433c8c6281f301e402680630006003c276846308f603e404d819101323d9c0028107022e029c09385450aaa223c1ec82130baa05942fb91350715049e09d8127183d04ee62481a31195049e0c88a5101ee08042c08187075227aa08bc191009a06548988c490cc2164c2aa8362820f01e40318003188230ac61881b910a230da07cc003020e02647b38005000203e408b806318c60efc00184ed08c619e47ee81791029045e03c8063000606544f08c4881f3018c00184ed08c630bc33c8fdd102a204c400847f0ab6045c10c80f8822f018c59b8b35032201e4001847b014e06548998c4909ca045a083c09b0005021e15b911280f3053c0018087024e00d4029849309da1dcc3bb85d710021db440a8fb920263bbc03c84ab072a0a3409d82a7020e1eba0a7c0031df6021a09ac2d3025f0adc340911308a6039a096c2b70fd904ae09683cb1f5902d6339800309da055c09682db0f8e205442d865b17360c5482283170fba1814155822b1d023e8a043c06318e901fe0b2905e80c7021c892806308f604d40438003001e086403f80b5010e040e25c85d3209102d603182b50972448400180b50bde06fc70640b5810e018c15a82c9226d021e0318087056a45c2043c06308f604d403182b50972433c03180031ad2069c05a805909da00e47518ee10ee607d43bd8ea7056a00e4231808710023b7476f87bf0c8e19c437a91510c02179c24186e30a461574411868f0e2a163205ac063056a45c403180c71a5901fe0d7807e815f371c770406380c611ec00c408386b2074c7ea406380c6003c0c7407f835a06540c8816700fe020c6f781c91b25020e0b381e120be08fa03fc4b10a9e390c08187ab04ea0602031c00308f6020c057807f178212cc15d85fd1dfe02d42ed81b3034e018a05ac2bb010612cc2fe8eff106a01fc5e080af000611ec6ad81a3037206bc6a18063827a029c15d816b00c60604658407f815e0644041800308f620d425985fd1c82131403f81b50bb606cc0d38f67014e1dcc062877f057605ac433818114b63cf40c4818d03e20f947aa8d2280ff01fc0418679015e000c00784ed08f617f472084c5057612cc41a8191025e180405a80c502d63424433818114b6068c0dc8f3d1a023f2468140b58bfa0aec2598eff087220d428280a70f2606bc684805f10ce05840b780b51aee055c095412f8bfa426a07cc5d7013200143dd8ecb0c8a0b1c1e58178815f02bc04185fd0966000c276809b0ee6200415d816b10ce29640278e86815f020c2fe82bb106a02bc00184ed08f6029c07c8e9d0ce245e46f440f9815e13b400182bb010617f404d85d7102a20d46ad908b206902be0418003001e13b40a7809b09221dcc2eb8801102a3f342e480af00b20aec2fe8e87049a05ac2be40af810602bc2768003029e026c3b985d7102a17f424882bb1f9a1724400816b10ce013c7438fde815f13b4001814f0922020c2fe90210a620aec41a809b0bae20547e687771e5a1dec7728679001e11ec05385cb015e00e407c812f00be) (ReplayFast.packedGroup 6 0xbe422a8685010d013e0278cea80f7000c4b78ce4809f166403d82190aae1414027812d045e068a096c4ef0ce645e2027c12d1ad20b24708850305f231d451087791e261ddc3b680390b9638fc0aa81f10176013c8b4807680f701ec675412f8d0223a203dc2c900f60694277819b019604ba0cdc599033635346c381e71ece161c45b8d8a834b04b40d280cb1a99069606580a71b86361c03582f90b0e3fd45ba412d9ad228843b9877f05920adc0d28c771a5e44f4479407b8b3201ec09780cb189e155c8c0812d1b2904be09781b9024a34120dcc00314421dec3b98edd0efe21e415b8d27094621b2097c125184101ee1b0807b014e370c5d88ba480f71414065807b036a04ba09ac135108501ee06581c108a6141403d812f9ad63414619812f09e200d488a407b856e0b2403d81a594421dcc3bf877b0ec20adc00185050d0204bc16981a5184206ce4208ff0834b23cc4748d2680f728843b9877f18ee34bc4798a1d00f628120d1cd051ba630ca091c123227d068633a8b3905c2215c21e8c68832b19f4029418f800633ca0bbc55521d505be02a8f6682d7026402ac77b00aa1dca0afd10b22c5056e278914882b305646f781a11b3105660dc8896829b1b9c246413f892218044f740559dca0d5c3bf80548247163c74a905e8233056c427800b2125044e1a2810881f7297c7ba8ab081d315fc074857c81d71e0405940e98a4a0532030c49900c1003e307800e81a31be440a80c5800e1f32030c4e500c1028e3ad808b0eb1024e562830b15cd01762808ffd13de15942b485e901d603ea023c04711c6017200dc02b00350236228844702d5014e029808d012637740018d331bc1024e04680530126335c0518ddd01d2000c3dc8de08147000c6f08bc306c201ac6ee87ff093203146f589ef18c619cc309803502be116c0c7408d80a6028c04680930226076406884e9017e05d425185d50cf22f8c5f28d2d18ea0564028860d0c6e18bc15185eb0886048c70882d31111044e049811301d200660b780188227014c00180a301262f8c6758be51c06031463a8efb0ef63b740af8acd12de184c708845b02324442051d16d011b04fc08980a30126014c068808d1c1a19e463a8d2d00a205dc708415f8946057c2b08a5882ef0b84727902b0f021cac76590f116721a42046c1751e8a005c01084a309fe1bbc3078fd702fa11e42f08be308b618bc77690f10d9e1ce439a808d1d8505d60018e02827f028c05f8092822724ec051c11301d204fc05181130126123c5f18ceb18ea3bec3bd8edd09462b344b78ffd0c2638442b08fc708b6046209fc0a300a6044c04980e9108e12644f786131ffa158409f8601091e19e402688e322d60a8c15c820510de0b4c18a9043173504fe2478c0521ad028e02980031c06014c089800319e6024c0518679000633cc70a8c7d006a3bec3bd8edd02ea386480f813f1f8d05d66798efb0ef63b945fa8bf30a0612dc8b5863b05460832089c093022605be01f82bb02dd04fe09f813c8227006404940a382ee1dc469a409380a6024c0518112824f3c9c6ee4113822608ec07641138066377402e811180063782051c1750222014c0518d1901da2ed433c8f231ba2076c2f781a48147014c0ba81130222024c07686790066049c27780a305c23b0415d813d034631a4300904a81473c8c2748b8b0ba60aec74e85f502b20c0c051898e824f3c8c6038d3f024e0aec09e8e9d0bea14845b08da8824f174c0f784cd024d05d608981110126014c07680a7000619e401982bb02ea17d474e41758ba634d45fa84e90a4205641078da103e61f42089c11101da05d46e080530222044c791867902ea0aec0ca84ef034618040d99035180234f474e85ef03b506ce40c83571a5a06b61708b9a8347129c31b41959a7e060e0f28e2082eb014c04981111a66044e05380031c2a079469a41118126014c0898f2717ca370433c80031c063b0409e8acd12de183470885210221044e02981131c1a370433c85cb0006380c0ba8e1120461f7440c835721122b320bac00312de380a089c93b0125017604784e70a02126475585ff00d61f0c3068ffd00ba15a42fc80eb846615943a9870502ea0852049c053012603ac6d880031bc2335c0358ddd0ffe37ac2778673134e044c6f4409380a6024c075867919d6000c701896f0305049e25186ef100e1e742af86130c1a168c3ad844708a2049a049c113012501862e98aeb0a8e1fe42f985f900c2117c24486b6822720d4077409381de014c02087b90cf2029c0018e1519e604740d79047134e1dec2eb84bb1dba20547e88e5280a7014c70440558cea0b8427b85370126393c42a885d172e411432c828d203a01542108364811b05b43948cef03ae0d4c5fb4053a2da24ec70d8de719f2014c0468e1f0cea06546f3867519f2115c0898c83006a063e28381198e1e085a089cde719f203140c7408d9bce33e40468d3b02262ff45fc860f09fe068a046cbfd17f2140c0628c831df61de4728808d027a1c640dc804d0bfa18ec15781190b5a16bc2c08fa90b9212bc25b8bf11fde34dc41582b90e6a207c65c87531c4a07fa08cc531096d02365fe8bf908ae18ec10b84b70e3e34da029c05301d6386c6f38cf91b9a411c3bd8edd1c8e17bc3bb8f2d0ec203bc026864b1bce1ee415d805f0966)))) (q (q (ReplayFast.packedGroup 6 0x168c22b90f2803b0074001801300f233ca00ec079025a12647fe8ef50a4a013447185fd230627bc3068613091e004c8a6800f000619e4184850519fe33ec2b08f510a9a1594656803700ea3f348a7805308b6188c040801d060101d640a88191d961eec1ab807481032dec247850110de02d40f8823d040a32f42bf83a71986067c0798531068a1e6203cc00f061214140ca893b00f234b4028807902b624ec00783090e6202c43c087871d961eec1ab8003001e19e403a8e1080f3000c49d8e03001e000c49d867912de408c03c8ec1017e38446e08081027901e605f896f1276003c33c8e0d1c2204bc03c4081a1461f1c3e28ecb0f761f8403ac6430c8a1b0c725807520a101e60a3881510323b2c3dd835709de000c0078679202a0b6c32282c320a21c5403ac25f02f500c625b863b1a6d004e04a8035013204b43bd8edd002603f40074013801e0254018800300da004c03a8e168027000c0098e1880db04440074031801e3bec3bd8ee5025a19e424c8031010217f429d8ef50982131c377892101fe1ffc307806d0c5e18d403882a3014a34dc18a873b00f103fe01a80ff1a7d0206007807585b60202018c00f06121414077812d0bfa003c1848679027e3bec2eb88150a76122c7a884991ffa158402688e3230627bc309806b0a02123c42380910a0a01d4169886f016a08dc45a8207040a05e40a480a5104200c4135813480eb17f433c8f5109323bd429888471df61ddc796877b0ec23b9418a82a300ea01346bc810f058504fe096849913de18040078efb0bae20543bd83571dba19e4184850509de04fc7e38ab10caa0b4c38785c90e5621bc73080ee825b05d4675812d001e00d407f8d2c8103020477d877b1dba3f1c36183571dca000c33c8b9b062a0a940bd412d825a003c184850502da03ba09fc13f1df505b60b68cea82f709ec80d416d89de01ac280800f0cf200d477d91810df2141c3bd813f09221724387835705a627bc45a860121e905360078511156213c4614407b830201ea023c4990bfe27bc30d8046826b43a4502401d891e0da484085a305a20d7c00e407b89de19dc03d89c0825f172c6e04111861214140ca40f981f2321a043c71900ad01ee2488bb680c30a543ea401589e2309a005c3ad03e609843c08f73001600240bd82c6801f0054030800318ba316c007918318c1018600a8ddd00f63c9c030407b8a0a01ec00a819480f7018400a807b0006334c6f18035022101ee8c18061802a003c6f44015802a31d400a811306c200540078061190d0056007807b002a021c0ba401586c204bc00a40e797f602c2043cf2701cd005600a80c100f5005603d800f1276383470884e9002a073452140158ce600540a7820f05961a2c544407b800601ec1b0813500f6003c1b0916d010e039e0018e1480f745cc03d8e11019614141178dc080f701ec28280e680f745cc708807b19d504fe3bd85d706ae20545cd813f095504460bf849121f1020617a8efa80bb13942aa888f20221712027c6e90299003e0278c63009e0444007804f1bb9003e027800f108e123c0488361093227bc04084e70bfe3aac2fc861b00b9020628280ef09323ff42af89ef0c26183430080bf0682068c169816d033602020b6c48f06c208040d2813d0bc243b42d1907f02d902066f5808119ad06960cc878f19ad068e2808505016a21bc0f88d9119ae07a46ae419b8b320d7428d408191223efc5cd400f809e34cc1b0819b09fe2f0c04084990cfa003a0cdccd71a3e04946f541998a0a06263388052826f000c63f4113800631f2009c67309de00d404c85070ef61dcc2eb87150e223b741ab8761102a1b7c19b8511026e004c233846505860b1c34f87df05ca225442681ed0c12195203dc03500f5013e8b9804e810f13fc24b86ef0d02183c0408e850111013e63a804f01ae013c0608dc1009e021c08985cb0fba20540c48ecb10261dfc33985d1173e34820c4c2cd0b961f74409877f102a3c14277818903ba2e7c68685870332280c1ac840b0b55062627786730b961f7440c83570dbe206c3d688170eda204c3bf88150a1216540cd8189110e07dc81682ed034a35120cdc4ef0ce634340a789d882270304089414789de051a089c1130ce613bc0cd81a2834b014401b8155066a01dc1208234831301440c441a39a2e2b8c69041138226066e02882eb031319cc2778ff10efe204c0a3d0351b81044e0e582cd000619cc277864b011e345c69380451526172c81a84c5102a206c28487ad056e044c68280f70b1e1a0c1839126822706ac71f81f1031203c40898146826b380c097c4ff09461bbc881408786c205d47088be5174901ee3398bc6809f013c6758c75010e00d403d813c825b25bc70840878006380c15b812f1c2101ee339901e809f013c28280870432039c282804f010e04b403d822f19d904b6282804f010e08bc04381af0b96000c1ac8049025a31bc63b806b05f209dc0f8809b0ee61de471b8f131ca208c40a8905f1886414c78e8fc4825b021c1ac82c91ef61dec76e8761056e40046c185ef04ba190c1618671039d021e1648087025a3312043c0870336345c09a81251b8504d668b84f1189e00d4282813483370b24096c40d08a6100c381807f085644aa043c0870196313a043c359059200d404390010bde3db2043c0cb1b86) (q (ReplayFast.packedGroup 6 0xc5472585ef0e59008633a8b3920da428a00bc015082a00548b98194802b02b400b8087002a177c0718106802f051c00b80250041005e0438015006e2f8c00b4021815a025407240178d0e13fc24e86ef0ebe183c5f680890042005c0be82f71d0a3be46638b99022215ac31786d7026100967918014804702340af40158cfa021c25a8037004600540b285df1d7e13146778a590a82158c1ba8025026e051c01b815901361dcc02c8e028047021c00a8037096a177c75481650092020c01580e8802b00540438147006e025405680e5096a00f40b385dd1d52008c0744015810e04dc0a3803701c603847018be3002a01643b98efb076a026a00ac08701c613ec01b80ad002a021c0718147026e038470180ad029e025427a8f550f02175c63a80351d72018c11f405990021dfc27d8827098e3f6c2ee84f500b21ef416986690cd61804308873909063b142ad809e804b06f4813401581ee01240e3835920be3e7c01380250ae20052091c4c5004d025e2628e6280ef034c05340379ad200dc056808701c601dc6ee812d024501de01b808701b233aa01bc12f028e025403980ad01ca37040978087026e051c01b83e7012e1dcc3bf87770eda200471b84b50cfe13ec02881551bea01dc5f18be51b360a8c5d28e0309ea3d543de81f105a6177428e84c70cd619a4300860b0906156c87e881f0e7215dc5fb86d50a52389c8918f24828f021c27d8df719d504fe151912e825f04bc63a413789f619fc28a412f825e04dc09f8e031126377209fc08701aa33aa09bc0e1010d04d607981931fe504ce2c381f322b1001600280b4825f3c8c63a412d8bbe041a092c019014d048e4498e02820f19fc5cc84c709f6183c083875e823301f44de811913f904766e28dea823305441168113939e2a5411389fe822313ec24f844881cf0204273867509ee1764023400583e6013a000c4f705d64434002800101cd040e0d38102821f04cc6c340b39c6a02ca082cf690f023dca026c04d007230ca013c1c70245006e013801a81131a0404440ff97aa2f440b78d62802b131428e4013802a004c07f816a809b316c5a08b4502d5002e02681970015000e0018fa88207000c0db40858006021207fc003169d03f60018df881f7000c5ff40f980062ff2068c0031bc903160018cf6817f000c70d40bd800633e205ac0031b99029e0018c828133000c703408780063822040c0031b7901ee0018d7280f3000c6b84075800632a2036c0031aa101ae0018e1e80cb000c642405d8006387202bc0031bcd01560018dca809f000c6d2404d8006311201dc00317dd00ce0018c80803b000c62940158006317a009c00316a1003e0018d3a800f34e4001c06b000e004c019803b002a017c33c800f003a3d1456690230c02269c0018e0d020635a2001c00f1c2213bc0018679000e01cc01c8ee102e6141c3bd8357092a2e6c32a880505be134201dc00f000e091c0078d2d0067001c00e80131e4604940078e108027001c0268013017a00560078d2c8027001c02a80190332013402e8013002a00cc003803b1e46060a019c06d000d00562788007057600cc00a80468077000c1248e148067001c01d8019014e129c032804f05c2192c05682bb0066373c5da8087027a0b3c18187651ec606143e2840f00ae0c5c7cd8ac680db029c7918dd080270134760805d00d6004c09e406b800e00640078dc080bb01540078ddc80ab001c069804d801e33aa00ec00f02e900561218014802719e416c8c6900261f1200ac67309de0b840d6886106ae10f43c48819062e2e5c1128fcc80271dfc72a81b2801f14140098195001d004e0078105000d003e00388350006003c0098e14801f000c00e8013000e00540638019014e378c00780bd19e9003e33c800e803b000c0098007003a19cc2778019023a029c4d18510803b00540098007017a13bc00380c700320474669867700ea2ac200ac01d00260054053401d803a2e0c003401d843245cc0fc40158032001a009c7b9000d003e82385d7102a172c28884bb000e010482381af0b51001e0098c750026003c80b800f000e004c4b78014801f000c0098c7d001e25bc003400f803a003c0098771184d001e026800f003a000c009800716922d3409b8c2300aa3d9c8928c34800f0174003804d001e0074009834116b6309c5ab816f1871001e02e804d000e0074009800f00d611c42f78537184d01ae00980f8809b0134007805d00f6007202ec0131915001e00990a9000e003c00e8003002619e437c8fcd00da00e440a88190b02175c7658ee506ae190c322809b0d861c3c2cf8191016a01e4169805d07b201ac63d405d801e007404a8858800f003c00e80130cf2053440a88130bae3b2c3bf8f670132026c000800700ba354c61484f1010101760c885810c8a167c05a8e4f1836017461240b5987601746444081801e004c33c814d102a175c062809880d714040358245190e05dc61c4079801e000c33c831505262e6a036c00f003a03447e6401d803a01360098112803b004c00e8c17002600540078679009a125c2ff85ef008d01360098c26808f0b6408c8642803b004c0238c16802701b403c8013031e01e409684991dea14fc29d84c7124213043779183003a004c007867916f22dec64d8cff19f6014407d82e1010e453c2e4902b027a) (ReplayFast.packedGroup 6 0x3ea017c0c1000d00ae0678006805302440034017823201f4089822904562732003c00707ae005a012c2dd054a0c5200ec0a718ea137c6fd801c801f01841c14001800210545f1400180020d0c5e080cf005d00062ee83710d621cf4038800109fa030c25a85150a3a033426f8c0516f601c45ef8bad035e457c015400d8a0613ec00340058d66403a001c03d017a000c0538219000e021c41a8005001e153c006803f0a62031c823877b0eee1d84796805700d601ec0128e4b007200ca001c087000624ec05e4003814e001c06380570006029c043800f0a9e01ea001c0a70432021c41a84b1001e153c08180370ef63b943bb8f2d005200e400380870082003c298805f018e02fc0018fc3009e24140c48ee88053029c00380c70312003c10c8087106a153c081803701f21ddc796877b1dca00e404a8edf0bde001c04384b100be04ac0078041010a14c404880430fae0544790810b01e200a431a4043800e017c0958085018e0a8c18a82d30cda08246d1403b891e00ea01ec93b010d00de04e9047007201e2019c34520f900060008b88805f00045c2401d8002309a00bc0011a59003e5d18086801b040c0d58074800b001402e4009816a08bc03540078002003a002c0050012001c0008d1d01920342003c0010012031c070800680130004019800518c2033c6124005800a003404c893b018a0b6c0068009013212c400c805500be00fc33a81570f8e0c541518e6f0fae01e408181511dbe3d9c01285ef0eee0d1423b8f2d04c500360648009800234f2002c001184a00cc0618c150cea00143bd8edd1f8e391c36187611dca0b6c0c58e4b1f5a0c54822825f0dee0f14155883b0f6100160198f67186e012c63940018012000400283d71c19002601b8001801a00240008b8f017900360008ceb00130034254800901aa31d2006c009014e20d4043400980123b0409e800d0cea0b8452f803d0f021e1c3958ecb1dca31a418b8437002e02d42ea801c802f00240068443054600bc300800b896a002a006c01700d612a47084009801a010c0938008801b002402180db008e035c0228ec1059604f476890410019011e0698042801b003405a80a7009e01ec0ce80f302aa061c02387810a121e5c08483c10269011e0f98785030d010e00080bd000200245c78cea801b003400b8deb002e036c0354009801200dc00280db1bd100de00280be803b3b9c3ab40158d121d62004c005000233ea002c005003a036c004400b8d1218da004c01500160024028867509ee0014023813f2071002601b8015001600240d08005003a138c09e8a93000a007406a8c488017002c6ee4015803a24ec00a4037803a00dc06c8004806f0014013c3d71b81007600283d7000233aa008c06f0c2613e2006c001002e33fa005c3d7000b001400080bc800b007406b800b00f6003400280111986013a008c03705d613dc059400d816a0034008803709ee0bac04380a700a202c43c087831d961db44cf849100b10046005807a801b034c00e400b801a002c01b8009009d002e00e800b01fa010c0ee82cd015613140568026801b002c07e801d05060202005c00b036202d2005c01d006e13dc0058719021e071407b80108017002c021801d006e13dc38c800d00a20bac058878105963b2c3dd8a190c8e0b0c18f838480230efc1658a43012e28a2006c0770039002e01b82eb038a007427b87190016014405887811d961eec32382c30bde097400e808f05960adc79e811a801713dc069800a8013002400684f70022002200ec04d00b602b400e80fd00c6048c5494063803a03f4026807f00b5013602b803709ee01340018d610249013601b805705c213dc031804d009d018e01b8057015a039c076401d80ae00dc03181a101ce0072004c58709ee04141a480090f3e451a02dc05b01fa019402b8037034202d200ec03700da213c3bf8a5f03420072036cb39006d019602d80fd00ae018e01b8b39109e1dfc52f812480b7016c0ef808680b701ec031805b035602b400b8057006e0b8418182cf1432072c027406380b6361c0e587e70101016e02b803705c213dc02d806d009b01340068011802232d202dc03709ee02d4099800d10a5016627385ff0bde191c38c8a9301f901360f98f6901d500f602882e1205500ae04d8e311f8d004e5658e4c8003000400a8017002635e4025806a8027004c00b805b00b1004e00b804d1dc21dcc3bf88790026005c015803d0bba1a3489684df1c21004e00980ad012a039402dc03d1e46000401e802b00b63842026c013009900f600b8013007a01360008dd0807b00f41eb802a807b00f400ac0151c2100f6026801500c600ac70280e1007a31ba031c08900ca018c01c808d010637a2046cf8f1ef10226032818d1bc1019600b8e19002e069c08e4063802e00ac080806500c6020c5c780fe81070b8405740639c22004c04a80ad00c501960098095015a3774031c83501c901660008c8a809b0bac057403d85d613dc5bf88708057000401b4013800200dc00b801300560f5c708401381c6004c00b8dea8027004c43c880b002500ae00980511016393a009c02b007a00e4325801301ba029a01ec02b006f005c035402b806e037c015403781be038c08083d7009900ae00b8c8a802700640098064804b026c3bd82db0cea3b7477287611c8e))) (q (q (ReplayFast.packedGroup 6 0x19d4016403f8cea02a401585ef054600e2003c077000d000e0018054807700fc00340198076001a002c05900320012005c00b000d005600a8006800300047624043803201645fb401f803e001a00bc001002e01c2020c05900320f9a01ed00d000d00e687e8006806f0004034403580020292018c09f000d003e0078006805f006402c8e0c805b0064708402b80060c62013c689000d009625a800680470064675401d8bba001a008c0070002004424e8049088e1144017401b80fa028a000c001000d00661eb8006802f00ac003c02500a619f40358003008201fc0c5400380320864003801d0005001e34485dd0036040400c8437008a10fc00381690eb21d6c37e8017061e008c013839d005a08b45858617160d00b64f2861713c5008e00d8045002e0c442ee8437000e1d6c3ac86fd02d2006421f910b0202008c016822b044a00d401889bf00be0172018c39d0c2e00c201ac03713a500c601b89ca805b008c00d816906d2006421f8101005a27cc1ce861713cd008e1b48019087e006c080822d044200b41ce80371532185c54740178036001c0b480190bba005c011822d044200f2011c01913e2089401b89d0802f177421b80070eb61d6437e801b02d20064022843f0202009c021839d045a27a430b89f4800f10dc00a8437003600d4003804d0032011421f85dd0062040437e8017086a008c027830f00722c2c561861704de2c1a01cc01b020200641168039158e276c30b811f1571013e00d81010046006421f8031008608b401c810115fa277c30b811f159d00e602c80010432100405081eb007212d41794043803210fc5948617161e09bc57d40238032008c1378043144a08ac57d404380320c3c50c822b1585008e00c843f00460c3c0218617161608ac51c404380da0062011c0190046185c587822b147d008e0398018802f013437e8437003600d40038019007e008c022843f0bba0404015821900a2012c25a8087002e010c200804f061e01bc360807394ea08ac594406f80322a4410e8a3e809f0064027861700db2c1c1158a2c809f0064545821d1471010e00c843f21560c3c56386171571001e2ee910b0056005425a804f006e001a01ac04d008a10dc2ee910b0eb21bf40138433005a00dc00c822b044a01b400d8001006a013c02182991d8901b601b8a01062227da02fc05900bd009e02c8019008a177421b8027045604ec03a805f8802028487e4035803208b41128034809b17740b1403593a20c444e3402d805a00d4188803d806e2a5a01ac037150100b600d8001003210dc110821d007a3b1402682990086283c1888a6a804f009c188830f1559009e584830b1569008e2ee801b000210dc24e8081003e157c02c87590eb6028c37e8061086a3e44041802322021ca200dc4370d12177400a875b0dfa006c02f8f912212018200dc059003200fc21b80150bba1a243ad84b500020f5c10c801b000a045c292857d004e36dc1bc836900ad009e02c85dd096a006c1eb8005086e0054344875b0002045c292857d221600fc015801904321ce401390050d5e01cc0a18070804f01641eb801b000a10dc00a85dd0d121d6c00081170a520064014800f0dfa12d40438045098a0864013401b803200a421b8015001e1774344875b0dfa12d40438045098a086480685772006051400d86b3200a009e0058e29010a01bc1f580748033006401d802680330064012c0290179006601380530ce201b40208437003200d403c85e100d600b40548efb036a3ef4361877b0e1e3b941ab87570e560b6c012865b0cae13cc0bd408780b21ca473281a880db016405f4027804e02d2024c06d0abe177400086890092458a03bc05900023bb400a84b50e721cd43948e650d9e01da042c13b080201d603a8093062204a203acaa715360c3c54f405580aa0b4c189401d80520072037c059032219ea02cd16d00b213840434059801e021a024c60d00dd00f64f689f10622275a014c0310079005e1ff835106b2015c00b4007809200a4219800701ea0162039c433009e00dc1d28073009200a4003814100b301d402c86630c5d01ce1d280570282022c02c862e80bb277c4ee831113a9015e0398170803b01cc02b40198032007201fc03f0039008e02e80228107019c086402f805e058200ac5dd00290036006866880f700347ed402d805a01ea03bc57f0c720e943178577028a38ba023c0410076011a004c0a30ea601dc1fc8009217d00ce02080310065011602283d70081017e24f805e805b4494043400f8056209a004c0090059001e007800681030744003407f8012062203ec009218101e6004819480a70024029401f803e001a03bc009124d01d60048f2a80e31f54003406f93de001a036cffd000d01a6783800680cf123c0034065959a001a031c96f000d0186437800680bf3eec003405d8c2a001a014c0290471016e415800680b300a41114057801203ba02ac277000d014605d8006809f02dc003404d80d2001a025c067000d011e0048db0808b00246ee404380520452020c00900ad00fe06480068077033400340398412001a01bc0b9000d00ce0048cd68063030c003402f8a02001a015c4fd000d0026003802b0d1600dc01980090a060be440f830906c200c40434009800e00ac01b802f001100de06580068067001c01d81530242) (ReplayFast.packedGroup 3 0x2c7f786630012010a000c027001e131c02d8019003a01140008041000a401402b800b07463bb400380a3010900160128027001e131c02d800100f600440228efb0ef63b9476e801d00960db40a18145002e000c2bb82a3000a002c7f78e290bde31e4524400180f605740b48001006e184400640118042011c017803300ce019400f8561003a018c0138011027a004c2f78039003600d40308435084e005200dc29d003500ce01980218042018c014801919963744015cefb0ef63b9401f4021805600a4033801100c600bc67f8021027900ae0248067005e3bec3bd8edd1dca00ac1518011007204e409e404980c6)) (q (ReplayFast.packedGroup 1 0x4014802280030114015802d001e131c0128019004e00440228efb0ef63b9404a801d00f6016c0008031007a14942b1804b06da052c00b80030546) (ReplayFast.packedGroup 0 0x76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26160 : (runProg 6 (evenMask 217) (s26160,get4 s26160 0) p26160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,Z5069,Z752,Z752⟩,⟨Z1546,(R (R Z6653 u47 47) u111 111),Z1546,Z1546⟩,⟨Z2594,(R Z7735 u34 34),Z2594,Z2594⟩⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,⟨(R u82 Z932 82),Z5201,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,(R u116 Z2892 116)⟩,⟨⟨Z459,Z4276,Z459,Z459⟩,⟨(R Z1196 u85 85),(R Z5505 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1997 101),Z7037,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z643 u5 5),Z4568,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1392 91),Z6096,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,Z7298,Z2276,Z2276⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R Z5096 u22 22),Z783,Z783⟩,⟨(R u27 Z1572 27),(R Z6738 u34 34),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2679 116),(R (R Z7835 u47 47) u111 111),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u72 Z285 72),Z4100,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z985,(R Z5317 u22 22),Z985,Z985⟩,⟨Z1851,Z6902,Z1851,Z1851⟩,(R u121 Z2930 121)⟩,⟨⟨Z498,(R Z4346 u22 22),Z498,Z498⟩,⟨(R u72 Z1235 72),Z5812,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2070 57),(R Z7118 u34 34),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3194⟩,⟨⟨Z679,Z4680,Z679,Z679⟩,⟨(R u91 Z1425 91),Z6263,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z7365 u47 47) u111 111),Z2341,Z2341⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,Z5125,Z810,Z810⟩,⟨(R Z1628 u64 64),Z6768,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨(R u72 Z382 72),Z4142,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u116 Z1035 116),(R Z5423 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1889 101),Z6934,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z541 91),(R Z4412 u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5989 u34 34),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z7173,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3293 128)⟩,⟨⟨Z700,Z4910,Z700,Z700⟩,⟨Z1501,(R (R Z6474 u47 47) u111 111),Z1501,Z1501⟩,⟨Z2378,(R (R (R Z7448 u34 34) u47 47) u111 111),Z2378,Z2378⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1659,Z6823,Z1659,Z1659⟩,Z2843⟩,⟨⟨(R u72 Z398 72),Z4184,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1158,(R Z5456 u22 22),Z1158,Z1158⟩,⟨(R u101 Z1933 101),(R (R Z6987 u47 47) u111 111),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z600 108),Z4500,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1371 27),Z6044,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2205 108),(R (R Z7243 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3326⟩,⟨⟨Z716,(R Z4964 u22 22),Z716,Z716⟩,⟨Z1529,(R Z6547 u34 34),Z1529,Z1529⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7655 u47 47) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,Z5076,Z761,Z761⟩,⟨Z1550,Z6713,Z1550,Z1550⟩,⟨(R Z2618 u52 52),(R (R (R Z7743 u34 34) u47 47) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z185 72),Z3875,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z936,(R Z5218 u22 22),Z936,Z936⟩,⟨Z1813,Z6872,Z1813,Z1813⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z480,Z4300,Z480,Z480⟩,⟨Z1201,Z5568,Z1201,Z1201⟩,⟨Z2019,Z7047,Z2019,Z2019⟩,(R u121 Z3144 121)⟩,⟨⟨Z666,Z4584,Z666,Z666⟩,⟨(R u27 Z1396 27),(R (R Z6150 u47 47) u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2294 37),Z7305,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z790,(R Z5100 u22 22),Z790,Z790⟩,⟨(R u91 Z1586 91),Z6746,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2686 116)⟩,⟨⟨Z293,(R Z4112 u124 124),Z293,Z293⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z5325 u22 22),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u108 Z1855 108),Z6909,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z504,(R Z4356 u22 22),Z504,Z504⟩,⟨(R u72 Z1239 72),(R Z5847 u124 124),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u121 Z2100 121),(R Z7129 u34 34),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3209 u118 118)⟩,⟨⟨Z683,Z4688,Z683,Z683⟩,⟨Z1447,Z6308,Z1447,Z1447⟩,⟨(R Z2351 u38 38),(R (R Z7390 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3470⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3786,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u72 Z814 72),Z5134,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1640,(R (R Z6774 u47 47) u111 111),Z1640,Z1640⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,⟨⟨(R u72 Z386 72),Z4152,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u82 Z1132 82),(R Z5429 u22 22),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1893 101),Z6940,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z554 91),Z4436,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1329 u18 18),Z5993,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2155 108),Z7186,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z704,(R Z4922 u22 22),Z704,Z704⟩,⟨Z1507,Z6510,Z1507,Z1507⟩,⟨Z2435,(R (R Z7456 u47 47) u111 111),Z2435,Z2435⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z913 82),Z5164,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6830,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2855⟩,⟨⟨(R u72 Z402 72),Z4214,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u21 Z1163 21),(R (R Z5461 u22 22) u124 124),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1940 101),(R Z6995 u34 34),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z607 108),Z4516,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),Z6056,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),(R (R (R Z7252 u34 34) u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3351⟩,⟨⟨Z720,Z4987,Z720,Z720⟩,⟨Z1534,(R Z6562 u34 34),Z1534,Z1534⟩,⟨(R u121 Z2516 121),(R (R Z7673 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z773 u111 111),Z5084,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1554 27),Z6720,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2627 116),(R (R (R Z7761 u34 34) u47 47) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3881,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z954 27),Z5243,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,(R u57 Z2915 57)⟩,⟨⟨Z484,(R Z4314 u22 22),Z484,Z484⟩,⟨Z1219,(R Z5644 u124 124),Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),Z7062,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u54 Z3166 54)⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R u27 Z1400 27),(R Z6194 u34 34),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R (R Z7338 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z799 u8 8),Z5105,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z6753,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4126,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1022 116),Z5341,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1859 108),Z6917,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z509,Z4372,Z509,Z509⟩,⟨(R u72 Z1247 72),Z5954,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2117,Z7137,Z2117,Z2117⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨Z1476,(R Z6312 u34 34),Z1476,Z1476⟩,⟨Z2356,(R (R Z7429 u47 47) u111 111),Z2356,Z2356⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z818 72),Z5139,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u128 Z1645 128),Z6784,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2815⟩,⟨⟨(R u72 Z390 72),Z4162,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5441 u22 22),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1897 101),(R Z6972 u34 34),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R u82 Z1344 82),Z5999,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2159 108),Z7194,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u128 Z3310 128)⟩,⟨⟨Z708,Z4933,Z708,Z708⟩,⟨Z1516,(R Z6533 u34 34),Z1516,Z1516⟩,⟨(R u108 Z2472 108),(R (R Z7481 u47 47) u111 111),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3564⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u82 Z921 82),(R Z5180 u124 124),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1759,(R Z6840 u34 34),Z1759,Z1759⟩,Z2859⟩,⟨⟨Z406,Z4238,Z406,Z406⟩,⟨Z1173,(R Z5476 u22 22),Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z7003,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3105⟩,⟨⟨Z612,Z4536,Z612,Z612⟩,⟨(R u91 Z1383 91),(R Z6064 u34 34),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),Z7266,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3359⟩,⟨⟨Z724,Z5038,Z724,Z724⟩,⟨Z1538,Z6578,Z1538,Z1538⟩,⟨(R (R (R Z2565 u18 18) u34 34) u52 52),(R (R (R Z7692 u34 34) u47 47) u111 111),(R (R (R Z2565 u18 18) u34 34) u52 52),(R (R (R Z2565 u18 18) u34 34) u52 52)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,(R Z5088 u22 22),Z777,Z777⟩,⟨(R u27 Z1564 27),Z6729,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2646,(R (R Z7789 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4064 u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z973 91),(R Z5295 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1847 116),Z6895,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2924 57)⟩,⟨⟨Z489,(R Z4328 u22 22),Z489,Z489⟩,⟨(R (R Z1227 u8 8) u22 22),Z5748,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u72 Z2056 72),(R (R Z7077 u47 47) u111 111),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u54 Z3178 54)⟩,⟨⟨Z675,Z4668,Z675,Z675⟩,⟨(R u27 Z1404 27),(R (R Z6214 u47 47) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,(R Z7356 u34 34),Z2329,Z2329⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,(R Z5112 u124 124),Z806,Z806⟩,⟨Z1608,(R (R Z6759 u47 47) u111 111),Z1608,Z1608⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R u72 Z334 72),(R Z4132 u22 22),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z5418 u22 22),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6923,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2946⟩,⟨⟨(R u27 Z518 27),Z4388,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5966,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2141 u34 34) u44 44),Z7146,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u128 Z3246 128)⟩,⟨⟨Z691,Z4720,Z691,Z691⟩,⟨Z1496,(R (R Z6332 u47 47) u111 111),Z1496,Z1496⟩,⟨Z2371,(R (R Z7439 u47 47) u111 111),Z2371,Z2371⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z823 72),(R Z5145 u124 124),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u128 Z1650 128),Z6791,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R Z2829 u53 53)⟩,⟨⟨(R u72 Z394 72),Z4172,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u21 Z1151 21),(R (R Z5451 u22 22) u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1902 101),Z6980,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z589 u44 44),Z4472,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u82 Z1350 82),(R (R Z6010 u47 47) u111 111),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2168,(R Z7228 u34 34),Z2168,Z2168⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z712,Z4948,Z712,Z712⟩,⟨(R Z1524 u22 22),(R Z6538 u34 34),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2476,(R Z7644 u34 34),Z2476,Z2476⟩,Z3570⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z927 82),Z5189,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,(R u54 Z2875 54)⟩,⟨⟨(R u65 Z441 65),Z4260,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,(R Z5484 u22 22),Z1184,Z1184⟩,⟨(R u101 Z1985 101),(R (R Z7011 u47 47) u111 111),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z628,Z4552,Z628,Z628⟩,⟨(R u91 Z1388 91),(R (R Z6081 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z7285 u47 47) u111 111),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3376⟩,⟨⟨(R Z747 u47 47),(R Z5058 u22 22),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1542,(R (R Z6610 u47 47) u111 111),Z1542,Z1542⟩,⟨(R u116 Z2581 116),(R (R Z7707 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z753,Z5071,Z753,Z753⟩,⟨Z1547,(R (R Z6654 u47 47) u111 111),Z1547,Z1547⟩,⟨Z2606,(R (R (R Z7736 u34 34) u47 47) u111 111),Z2606,Z2606⟩⟩,⟨⟨(R u72 Z178 72),Z3868,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u82 Z933 82),(R Z5208 u22 22),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1791,(R (R Z6858 u47 47) u111 111),Z1791,Z1791⟩,(R u128 Z2893 128)⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨(R Z1197 u85 85),(R (R Z5507 u22 22) u124 124),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),Z7042,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z647,Z4572,Z647,Z647⟩,⟨(R u91 Z1393 91),Z6126,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z7299,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,(R Z5097 u22 22),Z784,Z784⟩,⟨(R u91 Z1580 91),Z6739,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2680 116)⟩,⟨⟨(R u72 Z287 72),Z4104,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z989,(R Z5318 u22 22),Z989,Z989⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6905,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,(R Z4348 u22 22),Z499,Z499⟩,⟨Z1236,Z5813,Z1236,Z1236⟩,⟨(R u57 Z2076 57),Z7122,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 Z3196 128)⟩,⟨⟨Z680,(R Z4682 u124 124),Z680,Z680⟩,⟨(R u91 Z1426 91),Z6270,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,Z7371,Z2342,Z2342⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z811 72),Z5127,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1629 u64 64),(R Z6769 u34 34),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,⟨⟨(R u72 Z383 72),Z4144,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z5424 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1890 101),Z6935,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z544 91),Z4424,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5990 u34 34),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2148,Z7176,Z2148,Z2148⟩,(R u128 Z3294 128)⟩,⟨⟨Z701,Z4914,Z701,Z701⟩,⟨Z1503,(R (R Z6476 u47 47) u111 111),Z1503,Z1503⟩,⟨Z2379,(R Z7451 u34 34),Z2379,Z2379⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5159,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6824 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850⟩,⟨⟨(R u72 Z399 72),(R Z4194 u22 22),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u21 Z1160 21),(R Z5457 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1935 101),Z6990,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z602,(R Z4504 u124 124),Z602,Z602⟩,⟨(R u27 Z1374 27),Z6053,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2222 u111 111),(R Z7248 u34 34),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3337⟩,⟨⟨Z717,Z4966,Z717,Z717⟩,⟨Z1530,(R (R (R Z6550 u34 34) u47 47) u111 111),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z7658,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z764,Z5077,Z764,Z764⟩,⟨Z1551,Z6715,Z1551,Z1551⟩,⟨(R u116 Z2621 116),(R Z7746 u34 34),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u72 Z186 72),Z3876,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z941 27),(R Z5232 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R (R Z6876 u47 47) u111 111),Z1814,Z1814⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z481,(R Z4304 u124 124),Z481,Z481⟩,⟨Z1206,(R Z5569 u124 124),Z1206,Z1206⟩,⟨Z2028,(R (R Z7048 u47 47) u111 111),Z2028,Z2028⟩,(R u121 Z3149 121)⟩,⟨⟨Z668,Z4588,Z668,Z668⟩,⟨(R u27 Z1397 27),(R (R Z6152 u47 47) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),Z7332,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z793,(R Z5101 u22 22),Z793,Z793⟩,⟨(R u91 Z1590 91),Z6748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2689 116)⟩,⟨⟨Z298,Z4115,Z298,Z298⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z5326 u22 22),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u116 Z1856 116),Z6911,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2935 121)⟩,⟨⟨Z506,(R (R Z4360 u22 22) u124 124),Z506,Z506⟩,⟨(R u72 Z1241 72),(R Z5866 u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2102 121),(R Z7131 u34 34),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3211⟩,⟨⟨Z684,Z4690,Z684,Z684⟩,⟨(R u21 Z1449 21),(R Z6309 u34 34),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2353 u38 38),Z7423,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z815,(R Z5135 u124 124),Z815,Z815⟩,⟨(R u128 Z1641 128),Z6781,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2806⟩,⟨⟨(R u72 Z387 72),Z4154,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u82 Z1133 82),(R Z5431 u22 22),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1894 101),(R (R Z6941 u47 47) u111 111),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z557 91),Z4446,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1330,Z5994,Z1330,Z1330⟩,⟨(R u108 Z2156 108),Z7190,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 Z3304 128)⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨Z1510,Z6512,Z1510,Z1510⟩,⟨Z2450,Z7462,Z2450,Z2450⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z914 82),Z5174,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6833,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2856⟩,⟨⟨(R u72 Z403 72),Z4216,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u21 Z1164 21),(R Z5462 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1958,(R (R (R Z6996 u34 34) u47 47) u111 111),Z1958,Z1958⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z609 108),Z4520,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1380 91),Z6060,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),(R Z7255 u34 34),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3352⟩,⟨⟨Z721,(R Z4988 u124 124),Z721,Z721⟩,⟨Z1535,(R Z6564 u34 34),Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R (R Z7680 u47 47) u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z774 u111 111),(R Z5085 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1558 27),(R Z6721 u34 34),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2630 116),(R (R Z7771 u47 47) u111 111),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3882,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z964 91),Z5247,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1825,Z6890,Z1825,Z1825⟩,(R u57 Z2916 57)⟩,⟨⟨Z485,(R Z4316 u22 22),Z485,Z485⟩,⟨(R (R Z1222 u8 8) u22 22),Z5676,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7063 u47 47) u111 111),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u54 Z3167 54)⟩,⟨⟨Z672,Z4650,Z672,Z672⟩,⟨(R u27 Z1401 27),(R Z6196 u34 34),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R Z7343 u34 34),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R Z801 u8 8),Z5106,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6754 u34 34),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2696 116)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4128,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1025 116),Z5388,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1860 116),Z6920,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2942 121)⟩,⟨⟨Z510,Z4376,Z510,Z510⟩,⟨Z1249,Z5958,Z1249,Z1249⟩,⟨(R (R Z2138 u34 34) u44 44),Z7139,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z688,Z4708,Z688,Z688⟩,⟨Z1483,Z6328,Z1483,Z1483⟩,⟨Z2362,Z7432,Z2362,Z2362⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z820 72),Z5140,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1646,Z6785,Z1646,Z1646⟩,Z2824⟩,⟨⟨(R u72 Z391 72),Z4164,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1148,(R Z5443 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1898 101),Z6973,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z570,(R Z4460 u124 124),Z570,Z570⟩,⟨Z1345,Z6006,Z1345,Z1345⟩,⟨Z2160,Z7196,Z2160,Z2160⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z709,(R Z4934 u124 124),Z709,Z709⟩,⟨Z1519,(R Z6534 u34 34),Z1519,Z1519⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7637,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u82 Z922 82),Z5181,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1760,(R Z6842 u34 34),Z1760,Z1760⟩,(R u54 Z2862 54)⟩,⟨⟨(R u1 Z411 1),Z4240,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,(R Z5477 u22 22),Z1180,Z1180⟩,⟨(R u37 Z1970 37),(R (R Z7004 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z618,Z4540,Z618,Z618⟩,⟨(R u91 Z1384 91),Z6066,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),(R (R Z7267 u47 47) u111 111),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3372⟩,⟨⟨Z726,(R Z5039 u124 124),Z726,Z726⟩,⟨Z1539,(R (R Z6582 u47 47) u111 111),Z1539,Z1539⟩,⟨(R u116 Z2570 116),(R Z7695 u34 34),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R Z5090 u22 22),Z778,Z778⟩,⟨(R u27 Z1565 27),Z6731,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2674 116),(R (R Z7803 u47 47) u111 111),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4072,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z977 91),(R Z5313 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1848,(R (R Z6896 u47 47) u111 111),Z1848,Z1848⟩,(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z4332 u22 22),Z491,Z491⟩,⟨(R u72 Z1230 72),Z5757,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2057 72),(R Z7108 u34 34),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R Z3181 u64 64)⟩,⟨⟨Z676,Z4674,Z676,Z676⟩,⟨(R u91 Z1421 91),Z6250,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,(R (R (R Z7357 u34 34) u47 47) u111 111),Z2332,Z2332⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,Z5113,Z807,Z807⟩,⟨Z1614,Z6762,Z1614,Z1614⟩,(R u101 Z2738 101)⟩,⟨⟨Z352,Z4134,Z352,Z352⟩,⟨(R u116 (R u82 Z1031 82) 116),(R Z5420 u22 22),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u37 Z1879 37),Z6926,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z522 27),Z4398,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5982,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z7147 u47 47) u111 111),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,Z3252⟩,⟨⟨Z694,(R Z4724 u124 124),Z694,Z694⟩,⟨(R Z1498 u85 85),(R Z6454 u34 34),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,(R Z7444 u34 34),Z2374,Z2374⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z826,Z5146,Z826,Z826⟩,⟨(R u128 Z1651 128),(R Z6819 u34 34),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R Z2830 u53 53)⟩,⟨⟨(R u72 Z395 72),Z4176,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u21 Z1152 21),(R Z5452 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1903 101),(R Z6982 u34 34),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z592,Z4476,Z592,Z592⟩,⟨(R u82 Z1351 82),(R (R Z6011 u47 47) u111 111),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2170,Z7232,Z2170,Z2170⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z713,(R Z4952 u22 22),Z713,Z713⟩,⟨(R Z1526 u22 22),(R Z6540 u34 34),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u128 Z2477 128),(R Z7646 u34 34),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3862,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z929 82),(R Z5190 u124 124),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4264,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,(R Z5490 u22 22),Z1193,Z1193⟩,⟨(R u101 Z1987 101),(R (R Z7022 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z639 u5 5),Z4556,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),(R (R Z6082 u47 47) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7295,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3378⟩,⟨⟨(R Z749 u47 47),Z5061,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1543,(R (R Z6611 u47 47) u111 111),Z1543,Z1543⟩,⟨(R u116 (R u82 Z2582 82) 116),(R (R Z7718 u47 47) u111 111),(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z755,(R Z5073 u22 22),Z755,Z755⟩,⟨Z1548,(R (R Z6682 u47 47) u111 111),Z1548,Z1548⟩,⟨Z2613,(R Z7739 u34 34),Z2613,Z2613⟩⟩,⟨⟨(R u72 Z180 72),Z3873,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u82 Z934 82),(R Z5210 u22 22),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1799,Z6861,Z1799,Z1799⟩,(R u128 Z2894 128)⟩,⟨⟨Z475,Z4290,Z475,Z475⟩,⟨(R Z1198 u85 85),(R Z5508 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2011,(R Z7043 u34 34),Z2011,Z2011⟩,(R u121 Z3142 121)⟩,⟨⟨Z656,Z4576,Z656,Z656⟩,⟨Z1394,(R Z6130 u34 34),Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z7301,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,(R Z5098 u22 22),Z787,Z787⟩,⟨(R u91 Z1584 91),Z6742,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2683 116)⟩,⟨⟨(R u72 Z288 72),Z4107,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z995,(R Z5319 u22 22),Z995,Z995⟩,⟨(R u108 Z1853 108),(R Z6907 u34 34),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z500,(R Z4352 u22 22),Z500,Z500⟩,⟨(R u72 Z1237 72),(R Z5814 u124 124),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2093 121),(R (R Z7123 u47 47) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3197 128)⟩,⟨⟨Z681,(R Z4684 u124 124),Z681,Z681⟩,⟨(R u91 Z1428 91),(R (R Z6274 u47 47) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,(R (R Z7372 u47 47) u111 111),Z2345,Z2345⟩,Z3463⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3782,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u72 Z812 72),Z5131,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1631 u64 64),Z6771,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,⟨⟨(R u72 Z384 72),Z4148,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z5427 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1891 101),(R Z6936 u34 34),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z548 91),Z4428,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,(R Z5991 u34 34),Z1307,Z1307⟩,⟨Z2150,(R Z7178 u34 34),Z2150,Z2150⟩,(R u128 Z3298 128)⟩,⟨⟨Z702,Z4919,Z702,Z702⟩,⟨Z1504,(R Z6496 u34 34),Z1504,Z1504⟩,⟨Z2380,Z7453,Z2380,Z2380⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z5161,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6827,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2853⟩,⟨⟨(R u72 Z400 72),(R Z4196 u22 22),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u21 Z1161 21),(R Z5459 u22 22),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1936 101),(R Z6992 u34 34),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z604 108),Z4508,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1377 27),Z6054,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),(R Z7249 u34 34),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3339⟩,⟨⟨Z718,(R Z4976 u124 124),Z718,Z718⟩,⟨Z1531,(R (R (R Z6552 u34 34) u47 47) u111 111),Z1531,Z1531⟩,⟨(R u57 Z2503 57),Z7661,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,Z5079,Z771,Z771⟩,⟨Z1552,Z6716,Z1552,Z1552⟩,⟨(R u116 Z2623 116),(R (R (R Z7754 u34 34) u47 47) u111 111),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R u27 Z945 27),Z5236,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z6884,Z1815,Z1815⟩,(R u128 Z2905 128)⟩,⟨⟨Z482,Z4308,Z482,Z482⟩,⟨Z1208,(R Z5584 u124 124),Z1208,Z1208⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7058 u34 34),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3155⟩,⟨⟨Z669,Z4608,Z669,Z669⟩,⟨(R u27 Z1398 27),Z6162,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2299 u47 47),(R Z7333 u34 34),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z5102,Z796,Z796⟩,⟨(R u91 Z1591 91),Z6749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2692 116)⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨(R Z1014 u52 52),Z5333,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1857,(R (R Z6912 u47 47) u111 111),Z1857,Z1857⟩,(R u121 Z2939 121)⟩,⟨⟨Z507,(R Z4364 u22 22),Z507,Z507⟩,⟨(R u72 Z1243 72),(R Z5869 u124 124),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2106 121),(R (R (R Z7132 u34 34) u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z685,Z4696,Z685,Z685⟩,⟨(R u21 Z1455 21),(R Z6310 u34 34),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2354 u38 38),(R Z7424 u34 34),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3475⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3789,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z816,Z5136,Z816,Z816⟩,⟨(R u128 Z1642 128),Z6782,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2811⟩,⟨⟨(R u72 Z388 72),Z4156,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1135,(R Z5432 u22 22),Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z6944,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z558 91),Z4448,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1331 u18 18),Z5995,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2157 108),(R Z7192 u34 34),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3305 128)⟩,⟨⟨Z706,Z4926,Z706,Z706⟩,⟨Z1512,(R (R Z6514 u47 47) u111 111),Z1512,Z1512⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7463 u47 47) u111 111),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z918 82),(R Z5175 u124 124),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6834 u47 47) u111 111),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2857⟩,⟨⟨(R u72 Z404 72),Z4230,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1167,(R Z5463 u22 22),Z1167,Z1167⟩,⟨(R u37 Z1959 37),(R Z6999 u34 34),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z610 108),Z4524,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1381 91),(R Z6061 u34 34),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),Z7257,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3353⟩,⟨⟨Z722,Z5005,Z722,Z722⟩,⟨Z1536,Z6570,Z1536,Z1536⟩,⟨Z2537,(R Z7688 u34 34),Z2537,Z2537⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z775 u111 111),Z5086,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1559 27),Z6725,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,(R (R Z7782 u47 47) u111 111),Z2632,Z2632⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u91 Z967 91),Z5261,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z6891 u34 34),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,(R u57 Z2917 57)⟩,⟨⟨Z486,(R Z4320 u22 22),Z486,Z486⟩,⟨(R (R Z1224 u8 8) u22 22),Z5678,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u72 Z2050 72),Z7070,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u54 Z3175 54)⟩,⟨⟨Z673,Z4656,Z673,Z673⟩,⟨(R u27 Z1402 27),Z6198,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z7347,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z803 u8 8),Z5108,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z6755,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u72 Z331 72),(R Z4130 u22 22),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u82 Z1027 82),Z5399,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6921,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2944 121)⟩,⟨⟨Z511,Z4380,Z511,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5962,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R Z7140 u47 47) u111 111),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u128 Z3239 128)⟩,⟨⟨Z689,(R Z4712 u124 124),Z689,Z689⟩,⟨(R Z1494 u85 85),(R (R Z6329 u47 47) u111 111),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2366,(R Z7434 u34 34),Z2366,Z2366⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z821 72),Z5141,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u128 Z1647 128),Z6787,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R Z2827 u53 53)⟩,⟨⟨(R u72 Z392 72),Z4166,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u21 Z1149 21),(R Z5445 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1899 101),Z6976,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨(R u82 Z1347 82),Z6008,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2161,(R (R Z7197 u47 47) u111 111),Z2161,Z2161⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z710,(R Z4937 u22 22),Z710,Z710⟩,⟨(R Z1521 u22 22),(R Z6535 u34 34),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2474 108),(R (R Z7638 u47 47) u111 111),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3568⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R u82 Z924 82),(R Z5187 u124 124),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1761,(R (R (R Z6843 u34 34) u47 47) u111 111),Z1761,Z1761⟩,(R u54 Z2863 54)⟩,⟨⟨(R u65 Z434 65),(R Z4254 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,(R (R Z5478 u22 22) u124 124),Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z7007,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z621,(R Z4544 u124 124),Z621,Z621⟩,⟨(R u91 Z1385 91),Z6078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),(R (R Z7278 u47 47) u111 111),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3373⟩,⟨⟨Z729,(R Z5051 u124 124),Z729,Z729⟩,⟨Z1540,(R (R Z6584 u47 47) u111 111),Z1540,Z1540⟩,⟨(R u116 (R u82 Z2571 82) 116),Z7697,(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R Z5091 u22 22),Z780,Z780⟩,⟨(R u27 Z1566 27),Z6733,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2676 116),Z7806,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4084,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z980 91),(R Z5315 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1849 108),Z6899,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z496,(R Z4336 u22 22),Z496,Z496⟩,⟨Z1232,Z5784,Z1232,Z1232⟩,⟨Z2058,Z7112,Z2058,Z2058⟩,(R u128 Z3187 128)⟩,⟨⟨Z677,Z4676,Z677,Z677⟩,⟨(R u91 Z1422 91),(R Z6254 u34 34),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,(R Z7360 u34 34),Z2335,Z2335⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z808 72),Z5114,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1617,Z6764,Z1617,Z1617⟩,(R u101 Z2740 101)⟩,⟨⟨(R u72 Z380 72),Z4136,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u116 Z1033 116),(R Z5421 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1882 37),(R (R Z6927 u47 47) u111 111),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z524 27),Z4404,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5984,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),(R (R Z7158 u47 47) u111 111),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3263 u111 111)⟩,⟨⟨Z698,Z4904,Z698,Z698⟩,⟨(R Z1499 u85 85),(R Z6456 u34 34),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,(R Z7445 u34 34),Z2376,Z2376⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z830,Z5148,Z830,Z830⟩,⟨(R u128 Z1652 128),Z6820,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2837⟩,⟨⟨(R u72 Z396 72),(R Z4178 u124 124),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1155,(R Z5453 u22 22),Z1155,Z1155⟩,⟨(R u101 Z1904 101),Z6983,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z595 108),Z4490,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1352,Z6022,Z1352,Z1352⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z7233 u47 47) u111 111),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3317⟩,⟨⟨Z714,(R Z4955 u22 22),Z714,Z714⟩,⟨Z1527,(R Z6545 u34 34),Z1527,Z1527⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R (R Z7647 u34 34) u47 47) u111 111),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3863,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u82 Z930 82),(R Z5191 u124 124),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1773,(R (R Z6851 u47 47) u111 111),Z1773,Z1773⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u65 Z450 65),Z4268,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,(R (R Z5503 u22 22) u124 124),Z1194,Z1194⟩,⟨(R u101 Z1988 101),Z7025,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z640 u5 5),Z4560,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z6084 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7296,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3380⟩,⟨⟨(R Z750 u47 47),Z5062,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1544,(R (R Z6612 u47 47) u111 111),Z1544,Z1544⟩,⟨(R u116 (R u82 Z2583 82) 116),(R (R Z7725 u47 47) u111 111),(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5074,Z758,Z758⟩,⟨Z1549,(R (R Z6684 u47 47) u111 111),Z1549,Z1549⟩,⟨(R Z2616 u52 52),(R Z7742 u34 34),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u72 Z184 72),Z3874,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u82 Z935 82),(R Z5211 u22 22),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1812,(R (R Z6869 u47 47) u111 111),Z1812,Z1812⟩,Z2895⟩,⟨⟨Z478,Z4296,Z478,Z478⟩,⟨(R Z1200 u85 85),Z5514,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,Z7044,Z2016,Z2016⟩,(R u121 Z3143 121)⟩,⟨⟨Z665,(R Z4580 u124 124),Z665,Z665⟩,⟨(R u27 Z1395 27),(R Z6132 u34 34),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R (R Z7302 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z789,(R (R Z5099 u22 22) u124 124),Z789,Z789⟩,⟨(R u91 Z1585 91),(R (R Z6743 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2685 116)⟩,⟨⟨(R u72 Z289 72),Z4108,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z5323 u22 22),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u116 Z1854 116),Z6908,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2933 121)⟩,⟨⟨Z501,(R Z4354 u22 22),Z501,Z501⟩,⟨Z1238,Z5816,Z1238,Z1238⟩,⟨(R u121 Z2096 121),(R Z7128 u34 34),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3200 128)⟩,⟨⟨Z682,Z4686,Z682,Z682⟩,⟨(R Z1446 u124 124),Z6286,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2348,(R (R Z7383 u47 47) u111 111),Z2348,Z2348⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z813,Z5132,Z813,Z813⟩,⟨(R u128 Z1636 128),Z6773,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,⟨⟨(R u72 Z385 72),Z4150,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R Z5428 u22 22) u124 124),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1892 101),Z6937,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z550 91),Z4432,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1326,(R Z5992 u34 34),Z1326,Z1326⟩,⟨(R u108 Z2154 108),Z7182,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3299 128)⟩,⟨⟨Z703,Z4921,Z703,Z703⟩,⟨Z1506,Z6498,Z1506,Z1506⟩,⟨Z2381,Z7455,Z2381,Z2381⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z910 82),(R Z5162 u124 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6829 u34 34),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2854⟩,⟨⟨(R u72 Z401 72),Z4212,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u21 Z1162 21),(R Z5460 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1938 101),(R Z6993 u34 34),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z606 108),Z4512,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1378 91),Z6055,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),(R Z7251 u34 34),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3341⟩,⟨⟨Z719,Z4984,Z719,Z719⟩,⟨Z1533,(R Z6561 u34 34),Z1533,Z1533⟩,⟨(R Z2511 u53 53),(R (R Z7662 u47 47) u111 111),(R Z2511 u53 53),(R Z2511 u53 53)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z772 u111 111),Z5081,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1553,Z6719,Z1553,Z1553⟩,⟨(R u116 Z2626 116),(R Z7757 u34 34),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3880,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z951 27),Z5240,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1817,Z6885,Z1817,Z1817⟩,(R u57 Z2914 57)⟩,⟨⟨Z483,Z4312,Z483,Z483⟩,⟨Z1210,Z5634,Z1210,Z1210⟩,⟨(R (R Z2034 u8 8) u38 38),Z7059,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3158⟩,⟨⟨Z670,Z4616,Z670,Z670⟩,⟨(R u27 Z1399 27),Z6190,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z7337,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3747,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z798 u8 8),Z5104,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z6752,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4124,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 (R u82 Z1019 82) 116),Z5338,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6915,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2940 121)⟩,⟨⟨Z508,(R Z4368 u22 22),Z508,Z508⟩,⟨(R u72 Z1244 72),Z5871,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2112,(R Z7135 u34 34),Z2112,Z2112⟩,(R Z3233 u64 64)⟩,⟨⟨Z686,(R Z4700 u124 124),Z686,Z686⟩,⟨Z1470,(R Z6311 u34 34),Z1470,Z1470⟩,⟨(R Z2355 u38 38),Z7428,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨(R u72 Z817 72),Z5137,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1644,(R Z6783 u34 34),Z1644,Z1644⟩,Z2813⟩,⟨⟨(R u72 Z389 72),Z4160,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u82 Z1138 82),(R Z5439 u22 22),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1896 101),Z6971,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z560,Z4452,Z560,Z560⟩,⟨(R Z1332 u18 18),Z5997,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u108 Z2158 108),Z7193,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3306 128)⟩,⟨⟨Z707,Z4930,Z707,Z707⟩,⟨Z1513,(R (R Z6516 u47 47) u111 111),Z1513,Z1513⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z7474 u47 47) u111 111),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z920 82),Z5177,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6839 u34 34),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2858⟩,⟨⟨(R u72 Z405 72),Z4236,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1168,(R (R Z5470 u22 22) u124 124),Z1168,Z1168⟩,⟨(R u37 Z1961 37),Z7001,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z611 108),Z4530,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1382 91),(R Z6062 u34 34),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2260 108),(R (R Z7260 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3355⟩,⟨⟨Z723,Z5025,Z723,Z723⟩,⟨Z1537,Z6572,Z1537,Z1537⟩,⟨Z2541,(R Z7691 u34 34),Z2541,Z2541⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z776 u111 111),Z5087,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1560 27),(R (R Z6726 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,Z7785,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3884,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5294,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),Z6892,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2923 57)⟩,⟨⟨Z488,(R Z4324 u22 22),Z488,Z488⟩,⟨(R (R Z1225 u8 8) u22 22),Z5703,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u72 Z2055 72),(R Z7072 u34 34),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u54 Z3176 54)⟩,⟨⟨Z674,(R Z4664 u124 124),Z674,Z674⟩,⟨(R u27 Z1403 27),Z6210,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R Z7354 u34 34),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z805 72),Z5111,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1606,Z6758,Z1606,Z1606⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R u72 Z332 72),(R Z4131 u22 22),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u116 (R u82 Z1028 82) 116),Z5410,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R u108 Z1862 108),(R Z6922 u34 34),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z512,Z4384,Z512,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5964,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2140 u44 44),Z7143,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 Z3241 128)⟩,⟨⟨Z690,Z4716,Z690,Z690⟩,⟨(R Z1495 u85 85),(R (R Z6330 u47 47) u111 111),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2368,Z7438,Z2368,Z2368⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z822,Z5144,Z822,Z822⟩,⟨(R u128 Z1648 128),(R (R Z6788 u47 47) u111 111),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z2828 u53 53)⟩,⟨⟨(R u72 Z393 72),Z4168,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u21 Z1150 21),(R Z5450 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1901 101),(R (R Z6977 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z588 u44 44),Z4468,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u82 Z1348 82),(R (R Z6009 u47 47) u111 111),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2162,Z7200,Z2162,Z2162⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z711,Z4945,Z711,Z711⟩,⟨(R Z1522 u22 22),(R Z6536 u34 34),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u128 Z2475 128),(R Z7643 u34 34),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3569⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3860,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z925 82),Z5188,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1762,(R Z6846 u34 34),Z1762,Z1762⟩,Z2869⟩,⟨⟨(R u65 Z437 65),(R Z4256 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,(R Z5480 u22 22),Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z7010,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z622,Z4548,Z622,Z622⟩,⟨(R u91 Z1387 91),Z6080,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7281,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3375⟩,⟨⟨Z732,Z5057,Z732,Z732⟩,⟨Z1541,(R (R Z6609 u47 47) u111 111),Z1541,Z1541⟩,⟨(R u82 Z2577 82),(R (R Z7700 u47 47) u111 111),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z781,(R Z5093 u22 22),Z781,Z781⟩,⟨(R u27 Z1571 27),Z6737,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2677 116),(R (R Z7810 u47 47) u111 111),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z284 72),Z4098,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z982 91),(R Z5316 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 Z1850 116),Z6901,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2929 57)⟩,⟨⟨Z497,(R Z4344 u22 22),Z497,Z497⟩,⟨(R u72 Z1233 72),(R Z5811 u124 124),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u57 Z2067 57),(R (R Z7113 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3188 128)⟩,⟨⟨Z678,Z4678,Z678,Z678⟩,⟨(R u91 Z1423 91),Z6258,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2339,Z7362,Z2339,Z2339⟩,Z3449⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3776,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z809,Z5123,Z809,Z809⟩,⟨Z1620,Z6767,Z1620,Z1620⟩,(R u54 Z2764 54)⟩,⟨⟨(R u72 Z381 72),Z4140,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u116 Z1034 116),(R Z5422 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6930,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z531 27),Z4408,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5986,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z7165 u47 47) u111 111),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3292 128)⟩,⟨⟨Z699,Z4905,Z699,Z699⟩,⟨Z1500,Z6458,Z1500,Z1500⟩,⟨Z2377,(R Z7447 u34 34),Z2377,Z2377⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1653,Z6821,Z1653,Z1653⟩,Z2841⟩,⟨⟨(R u72 Z397 72),(R Z4180 u124 124),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1157,(R Z5455 u22 22),Z1157,Z1157⟩,⟨(R u101 Z1932 101),Z6986,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z598 108),Z4496,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,⟨(R u108 Z2198 108),(R Z7238 u34 34),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3319⟩,⟨⟨Z715,(R Z4962 u22 22),Z715,Z715⟩,⟨Z1528,(R Z6546 u34 34),Z1528,Z1528⟩,⟨(R u108 Z2479 108),(R Z7650 u34 34),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3864,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u82 Z931 82),Z5192,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1787,Z6854,Z1787,Z1787⟩,(R u116 Z2891 116)⟩,⟨⟨Z455,Z4272,Z455,Z455⟩,⟨(R Z1195 u85 85),(R Z5504 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1996 101),(R (R Z7029 u47 47) u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z642 u5 5),Z4564,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1391 91),Z6094,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z7297 u34 34),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3382⟩,⟨⟨Z751,Z5066,Z751,Z751⟩,⟨Z1545,Z6624,Z1545,Z1545⟩,⟨(R u82 Z2587 82),(R Z7733 u34 34),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26160 ok26160)
