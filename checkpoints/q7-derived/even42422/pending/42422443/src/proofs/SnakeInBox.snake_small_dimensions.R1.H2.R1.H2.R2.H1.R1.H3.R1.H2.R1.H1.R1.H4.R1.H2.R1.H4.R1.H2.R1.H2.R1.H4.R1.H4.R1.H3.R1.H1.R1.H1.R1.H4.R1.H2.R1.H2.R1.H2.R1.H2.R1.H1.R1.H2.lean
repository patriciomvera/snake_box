import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28674 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 3557138473) (lf 1135001673762045996) (lf 3557138473) (lf 3557138473)) (node (lf 141300197744817) (lf 108863664291910) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 8781650087062056714310) (lf 1925227) (lf 1925227))) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906349229) (lf 9150593952646429409308) (lf 15906349229) (lf 15906349229)) (node (lf 15906611405) (lf 9445525674049088651272) (lf 15906611405) (lf 15906611405)) (lf 2056437)) (node (node (lf 10330428900450345598984) (lf 131951864545291) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466967) (lf 1117018063457157164) (lf 466967) (lf 466967)) (node (lf 15101239497) (lf 1071934784022380558) (lf 15101239497) (lf 15101239497)) (lf 68726792364093)) (node (node (lf 52229017165839) (lf 1116999922857476160) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 990890333439754248) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162911) (lf 9445723845626832846880) (lf 123710025162911) (lf 123710025162911)) (lf 141303956119745))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 125357748518984) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 135804584968272) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517228) (lf 8781650099156684619868) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 16040452263) (lf 9297933719155262193694) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 1062924286098538504) (lf 13893165199) (lf 13893165199)) (lf 8121131093)) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 131956697628724) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 8191147086930162090010) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 1117009268907638868) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 1153019920428040206) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 8707755012281399296048) (lf 70925010329681) (lf 70925010329681)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 7084261376612771282968) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 7305550239107557474312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 107212585435160) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 1026926279431553064) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 6493974567954688507918) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 981886983952621714) (lf 878307492130979886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526441) (lf 1080987069293789256) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 1071941381092147226) (lf 68725718605909) (lf 68725718605909)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 138553767518332) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 1112518861070893088) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 9445795912016963928112) (lf 17248821469) (lf 17248821469)) (lf 3293467))) (node (node (node (lf 900812294652502150) (lf 3195229) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128655344107682) (lf 9297915703657241051164) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 6493974564656153624584) (lf 876623) (lf 876623)) (lf 9372026984762365821102)) (node (node (lf 2080563219) (lf 139651064135806) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607913) (lf 1117024660258488360) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038151) (lf 9445525677347623534606) (lf 14967038151) (lf 14967038151)) (lf 8523833451)) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1117019166726881382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 8781496943784004911136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14167680482238421270592)) (node (node (lf 106113677893785) (lf 774706006990356510) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 1071955129416925232) (lf 1581121) (lf 1581121)) (node (lf 16376496357) (lf 9445723861019995635772) (lf 16376496357) (lf 16376496357)) (lf 3326245)))) (node (node (node (node (lf 1161947396767301638) (lf 3359035) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 160532187676706) (lf 864790094165835828) (lf 160532187676706) (lf 160532187676706)) (node (lf 141300197728433) (lf 999907980940656710) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960235) (lf 9445804931310846591046) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 3342701) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142112670088899641358) (lf 1117018062383415324) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465223) (lf 8191201120230085984264) (lf 5436465223) (lf 5436465223)) (lf 2056439)) (node (node (lf 1253527) (lf 878294296917508126) (lf 1253527) (lf 1253527)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 8781641049076476379150) (lf 14295834777) (lf 14295834777)) (lf 141304224768189)) (node (node (lf 88521357615247) (lf 963880284506996808) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 806232303759261710) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 8781713116566119088160) (lf 140202699612319) (lf 140202699612319)) (lf 9482770504547611443392))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 125359359131744) (lf 1384489) (lf 1384489)) (node (lf 21743960136) (lf 135805658841168) (lf 21743960136) (lf 21743960136)) (lf 132507057823917)) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 131403384938639) (lf 1026926278760464414) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 8707854069482969071624) (lf 53331750412361) (lf 53331750412361)) (lf 16980582645)) (node (node (lf 85232590957988797898440714) (lf 1035935127954047016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 1035953271103864890) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 846761397710192666) (lf 6376087579) (lf 6376087579)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104918) (lf 131955758227542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 98416626106394) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 999895880608383024) (lf 53332555735073) (lf 53332555735073)) (lf 3260687))) (node (node (node (lf 1188989886728839174) (lf 3211601) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 101166412513416) (lf 8265006119719660945432) (lf 101166412513416) (lf 101166412513416)) (node (lf 598087) (lf 8707502788712033533960) (lf 598087) (lf 598087)) (lf 140203907735787)) (node (node (lf 12147990681) (lf 107214061830190) (lf 12147990681) (lf 12147990681)) (node (lf 106114751783081) (lf 8265042157312772997160) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745107) (lf 8117288046444081840142) (lf 1745107) (lf 1745107)) (lf 2023655)) (node (node (lf 51131384569883) (lf 125357413220398) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 1117018065336205384) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 6936768493214165762080) (lf 68725987057693) (lf 68725987057693)) (lf 9445881518900173848766)) (node (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 891811144321777712) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 8191246184813662093372) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440927))) (node (node (node (lf 11611119761) (lf 3342685) (lf 11611119761) (lf 11611119761)) (node (lf 7315267629) (lf 7379508363183486566428) (lf 7315267629) (lf 7315267629)) (node (lf 1486246157188972554) (lf 8117288043145546956808) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 132507192107185)) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 8264952087519248678956) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 8191201123528620867598) (lf 122609976533143) (lf 122609976533143)) (lf 16980599019)) (node (node (lf 12684894365) (lf 1008913531397734458) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026781) (lf 138554573095036) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 8191246169420499304480) (lf 1826911) (lf 1826911)) (lf 141304359002305)) (node (node (lf 106113677861009) (lf 900806796556959774) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010401) (lf 891816092325429308) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407143297191) (lf 8781713131959281877052) (lf 131407143297191) (lf 131407143297191)) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1144013271063314484) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 1071965574978715718) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 1153042459476590672) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697607) (lf 3309935) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702695) (lf 9372080982320913285148) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 891787498379329544) (lf 6375989319) (lf 6375989319)) (lf 2056403)) (node (node (lf 12416458905) (lf 963877533244899358) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 9298276001523035996206) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 9445804900524521013262) (lf 16711950489) (lf 16711950489)) (lf 141304224719085)) (node (node (lf 105014166282383) (lf 131954818703432) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 1112497969141694478) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 846773492338098224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 3825606697) (lf 136354743844984) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 1062970470351863900) (lf 56630687899719) (lf 56630687899719)) (lf 9298240007368016167116)) (node (node (lf 792721505079378056) (lf 3359103) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 26941189365801) (lf 131956697448478) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 8781650052977196253192) (lf 184724396580942) (lf 184724396580942)) (lf 16980549861)) (node (node (lf 102814874558611) (lf 1144021519011135528) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 9298167925027583557696) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 891797393983979546) (lf 14832853147) (lf 14832853147)) (lf 70927023726687)) (node (node (lf 1318945) (lf 1035951072684589152) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 806241101060374560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12987084341976450596896) (lf 8191345257408394657840) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375385))) (node (node (node (lf 110510650499207) (lf 3342673) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550791341) (lf 8264852999531353325596) (lf 12550791341) (lf 12550791341)) (node (lf 4899528713) (lf 6936669400828223897608) (lf 4899528713) (lf 4899528713)) (lf 140203907735727)) (node (node (lf 98966516727954) (lf 116561319952468) (lf 98966516727954) (lf 98966516727954)) (node (lf 132504104607919) (lf 9298059825442386935848) (lf 132504104607919) (lf 132504104607919)) (node (lf 2007253) (lf 9445453619753585475598) (lf 2007253) (lf 2007253)) (lf 17249018101)) (node (node (lf 10805813403) (lf 1144021519413788718) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751533025091634) (lf 9372062992111659581512) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861148) (lf 8191147090228696973344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841345)) (node (node (lf 88521357631633) (lf 139654084452478) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575583) (lf 135801497845808) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 990895278289190972) (lf 15772475619) (lf 15772475619)) (lf 3244321))) (node (node (node (lf 11544002704) (lf 3318163) (lf 11544002704) (lf 11544002704)) (node (lf 1450157) (lf 1026926278626246684) (lf 1450157) (lf 1450157)) (node (lf 1925325) (lf 9445453616455050592264) (lf 1925325) (lf 1925325)) (lf 132507124990128)) (node (node (lf 14429642887) (lf 1144021517937393688) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 1080969475228434476) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 8117459183229922230286) (lf 16711868629) (lf 16711868629)) (lf 17114816731)) (node (node (lf 1810589) (lf 1144021520219095098) (lf 1810589) (lf 1810589)) (node (lf 68723570860085) (lf 806229004821676040) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701903) (lf 990879885126402080) (lf 69825498701903) (lf 69825498701903)) (lf 141304358904001)) (node (node (lf 8264866511433774596240) (lf 837761899331797032) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862469153) (lf 103362079621180) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365720617126) (lf 1062958370958999622) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309873)))) (node (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 1008911879311720512) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 120952453726259) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 1071986461069115472) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524477583) (lf 7084324430306089467934) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 8781541966586139164680) (lf 6375989263) (lf 6375989263)) (lf 1728691)) (node (node (lf 1515673) (lf 131954482855966) (lf 1515673) (lf 1515673)) (node (lf 1564823) (lf 8265006135112823734324) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 720660608143589402) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224653501)) (node (node (lf 122606218076311) (lf 963886881576763476) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 999897533097164814) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8781496952580097933360) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 466985) (lf 138554572406908) (lf 466985) (lf 466985)) (node (lf 127008023060679) (lf 5682236760618164142088) (lf 127008023060679) (lf 127008023060679)) (lf 1957999)) (node (node (lf 10109185075051814371347) (lf 3506559) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11215908654132681343016) (lf 7379481348182792060968) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 6493947546356924235790) (lf 14698602707) (lf 14698602707)) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 900827139401121836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 1135032463308849216) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 9445624763136495632410) (lf 14698569883) (lf 14698569883)) (lf 115457138711701987074490430)) (node (node (lf 35736342749209) (lf 1144037463741677664) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 87968916832288) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8707863098672456384560) (lf 123710025212065) (lf 123710025212065)) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550791331) (lf 9371657643955939688476) (lf 12550791331) (lf 12550791331)) (node (lf 5436416009) (lf 8191047997842755108872) (lf 5436416009) (lf 5436416009)) (lf 140203773452463)) (node (node (lf 116560313417880) (lf 126456924602470) (lf 116560313417880) (lf 116560313417880)) (node (lf 106114751766673) (lf 1035953269895905320) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 8117360104038119899150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849851)) (node (node (lf 12684861595) (lf 963877534721294388) (lf 12684861595) (lf 12684861595)) (node (lf 16845873339) (lf 9298276029010826690656) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218653) (lf 7305757417884556427296) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590881)) (node (node (lf 106113677910169) (lf 810731505474502680) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 999895880608145456) (lf 17114325179) (lf 17114325179)) (node (lf 134156258156770) (lf 1153024867290447932) (lf 134156258156770) (lf 134156258156770)) (lf 3178789))) (node (node (node (lf 13691617436) (lf 3490145) (lf 13691617436) (lf 13691617436)) (node (lf 1941677) (lf 9150485866255372320796) (lf 1941677) (lf 1941677)) (node (lf 1794243) (lf 8117360100739585015816) (lf 1794243) (lf 1794243)) (lf 958547)) (node (node (lf 31338296188937) (lf 900827138327379996) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685090997) (lf 1026930677746565164) (lf 12685090997) (lf 12685090997)) (node (lf 15101255833) (lf 9445624756539425865742) (lf 15101255833) (lf 15101255833)) (lf 2072701)) (node (node (lf 18144022454287) (lf 1008913531800387648) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977629) (lf 1112497968739041288) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 1153009474127659040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224686305)) (node (node (lf 8265006124671490523280) (lf 1035920282936459304) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268019740704) (lf 1112518862949941308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912811049) (lf 8707854103567829532742) (lf 6912811049) (lf 6912811049)) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 1315079681447624738) (lf 864786795630952494) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 141300197744801) (lf 135802974240838) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 9445732873716808532038) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 1810637) (lf 7305757404690416893960) (lf 1810637) (lf 1810637)) (lf 2007267)) (node (node (lf 1261038684137005064) (lf 131954482839580) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516119) (lf 1135032461966671916) (lf 516119) (lf 516119)) (node (lf 16711950549) (lf 1152999578523009038) (lf 16711950549) (lf 16711950549)) (lf 114852675792889672658288700)) (node (node (lf 52228882915343) (lf 1135014321366990912) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 1062947927477813256) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 8707863089876363362336) (lf 140202833862863) (lf 140202833862863)) (lf 141303419248833))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 1035937875122503752) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 129754385449040) (lf 1728707) (lf 1728707)) (node (lf 200119438647340) (lf 9445732885811436437596) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 88520417992841) (lf 3506553) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819226767) (lf 9371720695450234617886) (lf 12819226767) (lf 12819226767)) (node (lf 16040845519) (lf 1071931485487497224) (lf 16040845519) (lf 16040845519)) (lf 8121131061)) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 8265006138411358617658) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 8707655920994969059354) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131228)) (node (node (lf 122608365592719) (lf 1144030866671910996) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 806241100657721370) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 8781541988576371720240) (lf 53332689952801) (lf 53332689952801)) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 1026907586659860504) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 639585919246123016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503584176538449985582)) (node (node (lf 14161240211) (lf 107212853870620) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381414440) (lf 9150449844055423057960) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852499029) (lf 6936696425724523053070) (lf 7852499029) (lf 7852499029)) (lf 974935)) (node (node (lf 1286173) (lf 900827139535339566) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9150593976835685220424) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 1153006175592775706) (lf 51133398294557) (lf 51133398294557)) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 139653279146110) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 1071944679626792992) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 9445804919216218685488) (lf 15101304993) (lf 15101304993)) (lf 3326235))) (node (node (node (lf 900812294652559497) (lf 3244381) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 128655344124066) (lf 1026915283509805084) (lf 128655344124066) (lf 128655344124066)) (node (lf 647179) (lf 6936696422425988169736) (lf 647179) (lf 647179)) (lf 9372026984762097385646)) (node (node (lf 5838725143) (lf 878287699444989976) (lf 5838725143) (lf 5838725143)) (node (lf 132503030800529) (lf 9298275998224501112872) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038103) (lf 7305757407988951777294) (lf 14967038103) (lf 14967038103)) (lf 8523833403)) (node (node (lf 1319069) (lf 878307492936286266) (lf 1319069) (lf 1319069)) (node (lf 1548349) (lf 1135033565236396134) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 9445579730438756728864) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14167680481138641207360)) (node (node (lf 106113677893777) (lf 783713206245113886) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260913) (lf 1112519961656279088) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 8707863105269526151228) (lf 1892455) (lf 1892455)) (lf 3408175)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 160532187676712) (lf 900818891184865332) (lf 160532187676712) (lf 160532187676712)) (node (lf 141300197728417) (lf 1112511167039520838) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846266603) (lf 999920069864292432) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 3162479) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567662002214) (lf 1135032460892930076) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 8707709954294892953608) (lf 6376005711) (lf 6376005711)) (lf 2023651)) (node (node (lf 10805780631) (lf 878300893987373086) (lf 10805780631) (lf 10805780631)) (node (lf 1515687) (lf 9150422825756193669166) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 9445723835731228196878) (lf 16711852185) (lf 16711852185)) (lf 139105067180253)) (node (node (lf 122606352326811) (lf 1008916280780783688) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714816837451367415836) (lf 806241099852414990) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699579551) (lf 9445795903220870905888) (lf 140202699579551) (lf 140202699579551)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 2751782921) (lf 131956428898400) (lf 2751782921) (lf 2751782921)) (node (lf 2654280) (lf 140749501890640) (lf 2654280) (lf 2654280)) (lf 139104396091565)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 131404458745999) (lf 1080969474288910366) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076936) (lf 8781641045777941495816) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114405)) (node (node (lf 85232590957989897410068490) (lf 131954482937896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 9298059838636526469184) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 8707709964190497603610) (lf 14967087323) (lf 14967087323)) (lf 9335178535360133824700)) (node (node (lf 8191210140627843104910) (lf 1117010368419266646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 84670381948954) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313249) (lf 1062946276331094064) (lf 70925010313249) (lf 70925010313249)) (lf 3293455))) (node (node (node (lf 1188989886728962057) (lf 3244369) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 828759099802173576) (lf 6346391615862070296604) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899528713) (lf 8781289765007005958152) (lf 4899528713) (lf 4899528713)) (lf 140203907735783)) (node (node (lf 14295474329) (lf 107214867136570) (lf 14295474329) (lf 14295474329)) (node (lf 97318524493969) (lf 1026930677478129704) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804051) (lf 8191075022739054264334) (lf 14832804051) (lf 14832804051)) (lf 2023639)) (node (node (lf 51131384602653) (lf 131954482987054) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 1080990367828721736) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 7305703374689027883040) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 10625756967207516225564) (lf 1144040762276560998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 96762392371248) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 8707755018878469062716) (lf 7181492323) (lf 7181492323)) (lf 3490079))) (node (node (node (lf 13758603409) (lf 3162463) (lf 13758603409) (lf 13758603409)) (node (lf 59927477755949) (lf 8264952078723155656732) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 8191075019440519381000) (lf 1695949) (lf 1695949)) (lf 141303419363505)) (node (node (lf 14429642899) (lf 125357413040152) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 8264979109117012951084) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 8707709957593427836942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003)) (node (node (lf 14832378013) (lf 125357413318714) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311931) (lf 139654084722814) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001999) (lf 8707755003485306273824) (lf 53332690001999) (lf 53332690001999)) (lf 141304358969585)) (node (node (lf 123708011454617) (lf 125354929946654) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 1112497972228702268) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108016365720846534) (lf 9445804925813288452156) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 1112519963132674118) (lf 141300197630113) (lf 141300197630113)) (node (lf 1958123) (lf 1062971565098647632) (lf 1958123) (lf 1958123))) (node (node (lf 783713206245908614) (lf 3482023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819243183) (lf 7379454321087469649950) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 8117459179931387346952) (lf 7449731143) (lf 7449731143)) (lf 2056371)) (node (node (lf 1319065) (lf 1008913529518686238) (lf 1319065) (lf 1319065)) (node (lf 1466535) (lf 9372062977818008420398) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 6493974574551758274586) (lf 16711753881) (lf 16711753881)) (lf 141304224719069)) (node (node (lf 122606352326799) (lf 1117002671837872200) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 98415820800014) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 8117414165925346115632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 3288670217) (lf 138553767100540) (lf 3288670217) (lf 3288670217)) (node (lf 12027664488512367419398) (lf 1071977669606621276) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 7084324435803647606824) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580936) (lf 9445732839631948070920) (lf 184724396580936) (lf 184724396580936)) (lf 16980549845)) (node (node (lf 120409073885339) (lf 878300894926897196) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 9371954901322555981888) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 8191246166121964421146) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634747998)) (node (node (lf 18144022470681) (lf 131956429316192) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 891811143248035872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976316379168) (lf 8707854091473201627184) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3408153))) (node (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774947) (lf 1026907586928295964) (lf 12550774947) (lf 12550774947)) (node (lf 663625) (lf 7305604282303086018568) (lf 663625) (lf 663625)) (lf 132507191861423)) (node (node (lf 116558702772370) (lf 117660831580246) (lf 116558702772370) (lf 116558702772370)) (node (lf 132503030849681) (lf 9371846801737359360040) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443482325) (lf 6936768483318561112078) (lf 16443482325) (lf 16443482325)) (lf 17249018041)) (node (node (lf 103914654638235) (lf 878304193998700596) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 9150621006130030886998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 8707655924293503942688) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808609)) (node (node (lf 106113677910173) (lf 1135043458626453624) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 990888681219186736) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 999902477678149692) (lf 15504007331) (lf 15504007331)) (lf 3277089))) (node (node (node (lf 13691486352) (lf 3342687) (lf 13691486352) (lf 13691486352)) (node (lf 15906250925) (lf 1080969474154692636) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 6936768480020026228744) (lf 1695939) (lf 1695939)) (lf 1153054011731837104)) (node (node (lf 7895918115861830975622) (lf 774704900767711243) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 8191246159524894654478) (lf 14430150809) (lf 14430150809)) (lf 17114816699)) (node (node (lf 14832607389) (lf 900827140743299136) (lf 14832607389) (lf 14832607389)) (node (lf 33539064438813) (lf 806232303356608520) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 999887084515360800) (lf 69825498701855) (lf 69825498701855)) (lf 141304358772929)) (node (node (lf 8265006124671624773784) (lf 864783497096069160) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96716463925156082222497824) (lf 135802303152188) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870067985174806694) (lf 1071965570347958342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326257)))) (node (node (node (node (lf 1006706695) (lf 3309885) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 125357211648064) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 120958292295760) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 200119438647402) (lf 1153051255569743952) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458762415) (lf 8264916051025648255006) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 9445624753240890982408) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450)) (node (node (lf 10805780617) (lf 1116999920575774750) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 1026926280236859444) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 8707583863400931000346) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224522429)) (node (node (lf 105014032031887) (lf 125358554243156) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 1062947927880466446) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 9445579739234849751088) (lf 53332690051153) (lf 53332690051153)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 335881) (lf 7084252369413516525592) (lf 335881) (lf 335881)) (node (lf 8486466157489772093634) (lf 5903597689503081414664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438324271)) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (node (lf 11215908654132681343016) (lf 7084360464600666636328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 6936669404126758780942) (lf 14430134419) (lf 14430134419)) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 1008913530458210348) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 9298276011418640646208) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 990876586591518746) (lf 16846119067) (lf 16846119067)) (lf 141304358887647)) (node (node (lf 53328528793625) (lf 126459139612774) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 135800424103968) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 8781650074967428808752) (lf 17248821471) (lf 17248821471)) (lf 3195163))) (node (node (node (lf 756688309946753158) (lf 3490135) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 102266259734690) (lf 7084306414808068325404) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 8707556831907562078216) (lf 13490512009) (lf 13490512009)) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 16107724944) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 131956697530408) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 8191147080333092323342) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615723)) (node (node (lf 14832345243) (lf 125357413269556) (lf 14832345243) (lf 14832345243)) (node (lf 138001394393243) (lf 9372063005305799114848) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 846764696245076000) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590849)) (node (node (lf 106113677910161) (lf 711654512695427100) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819226783) (lf 999897535378866224) (lf 12819226783) (lf 12819226783)) (node (lf 15839568098) (lf 8191345264005464424508) (lf 15839568098) (lf 15839568098)) (lf 3195173))) (node (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 1026937273742688284) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 8191147077034557440008) (lf 1925315) (lf 1925315)) (lf 1007699)) (node (node (lf 1261025489527685128) (lf 963877533110681628) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16443220149) (lf 9150485875051465343020) (lf 16443220149) (lf 16443220149)) (node (lf 16711868617) (lf 990869989521752078) (lf 16711868617) (lf 16711868617)) (lf 70926889492573)) (node (node (lf 52229017165851) (lf 125357413367872) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311925) (lf 98415418146824) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 8191345248612301635616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686273)) (node (node (lf 1335331) (lf 1116985076229275688) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 1071960077420576828) (lf 106115691421857) (lf 106115691421857)) (node (lf 8120770601) (lf 8781641079862801956934) (lf 8120770601) (lf 8120770601)) (lf 3506485))))) (node (node (node (node (node (lf 286731) (lf 3506487) (lf 286731) (lf 286731)) (node (lf 160531650773026) (lf 900815592649981998) (lf 160531650773026) (lf 160531650773026)) (node (lf 141300197728441) (lf 990900781685899334) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255283307) (lf 8781713137456840015942) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105864873598986) (lf 3260781) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 1035953269090598940) (lf 61026184060943) (lf 61026184060943)) (node (lf 1941709) (lf 846751502105542664) (lf 1941709) (lf 1941709)) (lf 2007251)) (node (node (lf 10805780631) (lf 1116999920441557020) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 9298276000423524368428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 8191345238716696985614) (lf 15101239449) (lf 15101239449)) (lf 141304224768237)) (node (node (lf 86441664369572614550798358) (lf 1144021520621748288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570745373) (lf 1071955126732570632) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 8781650066171335786528) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506747171700960))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 1135017066924834888) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 135805524607056) (lf 1859779) (lf 1859779)) (node (lf 139104396091627) (lf 8781713149551467921500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316511015049) (lf 3539321) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583343) (lf 7379508364282998194206) (lf 16040583343) (lf 16040583343)) (node (lf 14966972559) (lf 1152996279988125704) (lf 14966972559) (lf 14966972559)) (lf 8389566549)) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 1026926280639512634) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 9445525683944693301274) (lf 6241869907) (lf 6241869907)) (lf 9445872513900345131196)) (node (node (lf 7010483411371519295630) (lf 1008923977362178134) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 891811142845382682) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 9445624775231123537968) (lf 70925010329633) (lf 70925010329633)) (lf 3211535))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101166882300070) (lf 1026913084218081304) (lf 101166882300070) (lf 101166882300070)) (node (lf 1646665) (lf 8117206978352254140424) (lf 1646665) (lf 1646665)) (lf 13503584176538181550126)) (node (node (lf 12147957907) (lf 107212988088350) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783085) (lf 9371810772940340330536) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287651155091538) (lf 7305631307199385174030) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2040055)) (node (node (lf 33537319477275) (lf 954870335063883822) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 1035953272043389000) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 8781641055673546145818) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 131956831969382) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 1071944680231256096) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 891816085681651772) (lf 141302345474209) (lf 141302345474209)) (lf 3490077))) (node (node (node (lf 122891) (lf 3277149) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 7305631303900850290696) (lf 876635) (lf 876635)) (lf 9372022478413690945710)) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 9372080988917983051816) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430036119) (lf 846754800640425998) (lf 14430036119) (lf 14430036119)) (lf 8255266875)) (node (node (lf 12684894365) (lf 900827140340645946) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 1144040764491153510) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 891800692518862880) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002361)) (node (node (lf 123705863938193) (lf 810734804009386014) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 1153019922709741616) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 8781650081564498575420) (lf 7449927751) (lf 7449927751)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 954862086713409588) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 1062958375723958342) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941739) (lf 1062970465587003472) (lf 1941739) (lf 1941739))) (node (node (lf 113811198713999) (lf 3211631) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122137102) (lf 1144046257217454108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747535) (lf 8781496930589865377800) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 9150485876150976970798) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 8707863079980758712334) (lf 16711950537) (lf 16711950537)) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 125357748936776) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 1112485874513608718) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 9445804910420125663264) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 1135030261064368224) (lf 26940786663433) (lf 26940786663433)) (node (lf 2654292) (lf 140754065293392) (lf 2654292) (lf 2654292)) (lf 132507057627309)) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 1026943870946770974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513262256791076936) (lf 9445723832432693313544) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114389)) (node (node (lf 87421711769747) (lf 1116999921246863400) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 1080987068756918336) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 8781496940485470027802) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 8191210140627843072142) (lf 1144031966183538774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 135800021450778) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010214945) (lf 1071953475720052784) (lf 70925010214945) (lf 70925010214945)) (lf 3326223))) (node (node (node (lf 84122371432583) (lf 3260753) (lf 84122371432583) (lf 84122371432583)) (node (lf 101166882300040) (lf 6420178592157042720796) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436416071) (lf 9445372551661757775880) (lf 5436416071) (lf 5436416071)) (lf 132507192058031)) (node (node (lf 14295670937) (lf 107215269789760) (lf 14295670937) (lf 14295670937)) (node (lf 132503030849705) (lf 1080973873006575656) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 8707583856803861233678) (lf 16443482325) (lf 16443482325)) (lf 2039929)) (node (node (lf 10478164998020239958042) (lf 1116999921649516590) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1531963) (lf 1117024662405972040) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 792721500716531744) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 10625756967207516225560) (lf 136355549569144) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 98418102501424) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8781541995173441486908) (lf 15504023779) (lf 15504023779)) (lf 3178785))) (node (node (node (lf 13758734481) (lf 3211615) (lf 13758734481) (lf 13758734481)) (node (lf 7315365933) (lf 8264979100320919928860) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 8707583853505326350344) (lf 1679555) (lf 1679555)) (lf 141303419347121)) (node (node (lf 10671546503) (lf 131954482806808) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 8265006130714777223212) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 9445579720543152078862) (lf 15101255893) (lf 15101255893)) (lf 16980598971)) (node (node (lf 121508719763613) (lf 131954483085370) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 1117024664419237990) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 8781541979780278698016) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969537)) (node (node (lf 123708011454609) (lf 1134993977180651550) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567473) (lf 103359462211635) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846502) (lf 990900775847329862) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244337)))) (node (node (node (node (lf 1597603) (lf 3178813) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 900822189719748666) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1153030368271532102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925347) (lf 1071978764487606352) (lf 1925347) (lf 1925347))) (node (node (lf 927828394321764486) (lf 3359091) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702671) (lf 1026913084620734494) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 8191246156226359771144) (lf 5302181903) (lf 5302181903)) (lf 1859795)) (node (node (lf 12416393353) (lf 125357413089310) (lf 12416393353) (lf 12416393353)) (node (lf 1466519) (lf 8264979113515059462196) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 6936696432321592819738) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224719037)) (node (node (lf 122608365609119) (lf 1135017070347386952) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 135799216144398) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 8191201142220318539824) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 401449) (lf 131956831551590) (lf 401449) (lf 401449)) (node (lf 12027736546106405347334) (lf 1071986465699643500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9298240007368015970476)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 7379472340983537303592) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 8781713103371979554824) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 102815008776339) (lf 878304193461829676) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 131956697727040) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 8707755000186771390490) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 35736342749213) (lf 1117015865977405536) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 87966299349024) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 8781641067768174051376) (lf 15101321437) (lf 15101321437)) (lf 3424537))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000419) (lf 1080950782456741916) (lf 15772000419) (lf 15772000419)) (node (lf 5436416009) (lf 693629114774667272) (lf 5436416009) (lf 5436416009)) (lf 140203773485287)) (node (node (lf 116560313385106) (lf 123158389719136) (lf 116560313385106) (lf 116560313385106)) (node (lf 106114751766697) (lf 1026943871617859624) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 7305703364793423233038) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 121506840682651) (lf 878307492533633076) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 131956697989216) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441811996) (lf 8781442900588476366880) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023808577)) (node (node (lf 123705863954589) (lf 1144050657881211000) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 990890336124108848) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 1062952873400860732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293473))) (node (node (node (lf 13691617424) (lf 3375457) (lf 13691617424) (lf 13691617424)) (node (lf 1548461) (lf 9298023790048298139676) (lf 1548461) (lf 1548461)) (node (lf 1794255) (lf 7305703361494888349704) (lf 1794255) (lf 1794255)) (lf 140753663541424)) (node (node (lf 1253401) (lf 878296495806578716) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9298023798844391161900) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 8707754993589701623822) (lf 15101255881) (lf 15101255881)) (lf 16846119099)) (node (node (lf 14832607389) (lf 954870336271843392) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860061) (lf 806241099449761800) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 1062937480238071840) (lf 69825364451359) (lf 69825364451359)) (lf 141304224751857)) (node (node (lf 8265006124671624773776) (lf 900812294115098664) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241712) (lf 990895284127760444) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121016393) (lf 1153030364848586822) (lf 8121016393) (lf 8121016393)) (lf 3375413)))) (node (node (node (node (lf 1543577607) (lf 3326269) (lf 1543577607) (lf 1543577607)) (node (lf 11745419427) (lf 131954281414720) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 120954265763920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 200118431989804) (lf 1153052355081388112) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 9731956873) (lf 3408249) (lf 9731956873) (lf 9731956873)) (node (lf 131403519221903) (lf 1026915283644022814) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972615) (lf 990866690986868744) (lf 14966972615) (lf 14966972615)) (lf 2007157)) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 9298023803242437673012) (lf 1368215) (lf 1368215)) (node (lf 1117015867253129368) (lf 792718202181648410) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104664527069)) (node (node (lf 122606218076303) (lf 1035944475614822484) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 1112518859862933518) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 891809488611885104) (lf 70925010329693) (lf 70925010329693)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 3288670217) (lf 8264843990133075312664) (lf 3288670217) (lf 3288670217)) (node (lf 7896134315035445444742) (lf 6493893499862860808200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 69826438291503)) (node (node (lf 1269907) (lf 3211649) (lf 1269907) (lf 1269907)) (node (lf 1369121227842879528) (lf 7084387486198430908456) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 7305604285601620901902) (lf 14698569875) (lf 14698569875)) (lf 991351)) (node (node (lf 981886983952629915) (lf 125357413204012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 9372062987713613070400) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 999883785980477466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358756543)) (node (node (lf 53330676293663) (lf 16107995331) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 1112511164489383968) (lf 4362592287) (lf 4362592287)) (node (lf 15101321377) (lf 9445732861622180626480) (lf 15101321377) (lf 15101321377)) (lf 3244315))) (node (node (node (lf 900803498022609030) (lf 3539287) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128654538801314) (lf 7379454319987958022172) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490503816) (lf 8781343808202534502408) (lf 13490503816) (lf 13490503816)) (lf 9372026984762366017710)) (node (node (lf 2080579607) (lf 136352529252472) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833297) (lf 1117018063188721704) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038163) (lf 8707655914397899292686) (lf 14967038163) (lf 14967038163)) (lf 8389615707)) (node (node (lf 12684861595) (lf 131954483036212) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 9372081019704308629600) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344076) (lf 8191201133424225517600) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889394241)) (node (node (lf 123705863954577) (lf 131951865495580) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 1062947930162167856) (lf 17114325167) (lf 17114325167)) (node (lf 16376439010) (lf 8707854098070271393852) (lf 16376439010) (lf 16376439010)) (lf 3227941))) (node (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812916909) (lf 1026943870812553244) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 8707655911099364409352) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586)) (node (node (lf 1261038684137005078) (lf 1008913529384468508) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1098981675520925874) (lf 1035953270164340780) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430052505) (lf 999877188910710798) (lf 14430052505) (lf 14430052505)) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 1035935129564659776) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221912093) (lf 74774777298952) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862875) (lf 8707854082677108604960) (lf 140202833862875) (lf 140202833862875)) (lf 141303956250849)) (node (node (lf 1368227) (lf 864785696119324716) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 1153024870713393212) (lf 141300197744829) (lf 141300197744829)) (node (lf 197918938693672) (lf 9445723866517553774662) (lf 197918938693672) (lf 197918938693672)) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 160532187643938) (lf 837768496401563700) (lf 160532187643938) (lf 160532187643938)) (node (lf 106115557105825) (lf 1112510067527876678) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960547) (lf 9445795924111591833670) (lf 7449960547) (lf 7449960547))) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 131956697432092) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 8117414143935113560072) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 10268893321) (lf 1144021518205829148) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 9372062976718496792620) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 8707854072781503954958) (lf 16711852233) (lf 16711852233)) (lf 141304224768221)) (node (node (lf 86441664369572614550765582) (lf 954873085252239432) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919687724) (lf 806229005224329230) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699612375) (lf 9445732852826087604256) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506747171569856))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1144024266179592264) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 21743960136) (lf 130853897093200) (lf 21743960136) (lf 21743960136)) (node (lf 139104396091621) (lf 8781713150650979549278) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97317584773263) (lf 3187075) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040452239) (lf 1026919681690599454) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 8191345235418162102280) (lf 16040714383) (lf 16040714383)) (lf 8389566517)) (node (node (lf 85232590957989897477251082) (lf 125357413171240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9298167921729048674362) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 7305757414586021543962) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345000124)) (node (node (lf 8191075032088930599054) (lf 125358688460886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 84667764465690) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 990888681219424304) (lf 70925010313297) (lf 70925010313297)) (lf 3244303))) (node (node (node (lf 1188989885655097350) (lf 3178833) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 96768366002312) (lf 7379508360984463310872) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436416071) (lf 8190993954647226564616) (lf 5436416071) (lf 5436416071)) (lf 132507192090855)) (node (node (lf 14295474323) (lf 107213659177000) (lf 14295474323) (lf 14295474323)) (node (lf 132503030849709) (lf 7822320299542938452008) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 720654011073822734) (lf 14832804051) (lf 14832804051)) (lf 2089207)) (node (node (lf 51129505521691) (lf 1008913530592428078) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 131956697792584) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 8707863086577828479002) (lf 53332555767837) (lf 53332555767837)) (lf 9445881521099733975230)) (node (node (lf 10625612834976808796184) (lf 1117019164512288870) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 846775148047990832) (lf 4228243487) (lf 4228243487)) (node (lf 17248821409) (lf 8117459208518689669180) (lf 17248821409) (lf 17248821409)) (lf 3359007))) (node (node (node (lf 221195) (lf 3293533) (lf 221195) (lf 221195)) (node (lf 4094042157) (lf 7084333436405832597532) (lf 4094042157) (lf 4094042157)) (node (lf 745483) (lf 720650712538939400) (lf 745483) (lf 745483)) (lf 141303419363565)) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 7084333445201925619756) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 8117414147233648443406) (lf 122609976631495) (lf 122609976631495)) (lf 17114833147)) (node (node (lf 14832378013) (lf 963877535123947578) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026797) (lf 136355549839480) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 8117459193125526880288) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002353)) (node (node (lf 123708011454621) (lf 837756401773658142) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222010417) (lf 1153057306105086000) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407143526599) (lf 9445732868219250393148) (lf 131407143526599) (lf 131407143526599)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 1116991673299042356) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 1112518863621029958) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943843) (lf 1071977664975962192) (lf 16040943843) (lf 16040943843))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 9372062967922403770396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465167) (lf 9445579717244617195528) (lf 5436465167) (lf 5436465167)) (lf 2056419)) (node (node (lf 10805780617) (lf 900827138461597726) (lf 10805780617) (lf 10805780617)) (node (lf 2023609) (lf 9150593962542034059310) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 8781713106670514438158) (lf 15101141145) (lf 15101141145)) (lf 139105067049149)) (node (node (lf 122606352326807) (lf 1035937878545055816) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 891811142040076302) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 7305757426680649449520) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 2751782921) (lf 16107995280) (lf 2751782921) (lf 2751782921)) (node (lf 1630279) (lf 999920075568562268) (lf 1630279) (lf 1630279)) (lf 139104127590573)) (node (node (lf 97317584773257) (lf 3539325) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 9298167906335885885470) (lf 1450033) (lf 1450033)) (node (lf 184723389923400) (lf 8707863076682223829000) (lf 184723389923400) (lf 184723389923400)) (lf 16712114357)) (node (node (lf 102815008792731) (lf 1135014319756378152) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 9150593972437638709312) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 9445579727140221845530) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 125359359549536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 990890334647713818) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12987084341976450695200) (lf 1153018270220681264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391763))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468579) (lf 7895918118056491204636) (lf 11745468579) (lf 11745468579)) (node (lf 44535120453641) (lf 6493947543058389352456) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735759)) (node (node (lf 14295670941) (lf 109964250185800) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783057) (lf 9150485872852442087464) (lf 106114751783057) (lf 106114751783057)) (node (lf 1810645) (lf 8781370833098833657870) (lf 1810645) (lf 1810645)) (lf 13872528070710259515448)) (node (node (lf 10805813403) (lf 1135014320159031342) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399003) (lf 9298276015816687157320) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839366271999406669852) (lf 8117360113933724549152) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841377)) (node (node (lf 10625756967207516209176) (lf 138554572824700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 96765009854512) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 9445624781828193304636) (lf 15369789603) (lf 15369789603)) (lf 3211553))) (node (node (node (lf 13758734493) (lf 3277151) (lf 13758734493) (lf 13758734493)) (node (lf 12685025453) (lf 8265006121918684200988) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 8781370829800298774536) (lf 1794253) (lf 1794253)) (lf 140753663541484)) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 1026926279699988524) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 891790796914212878) (lf 14430150857) (lf 14430150857)) (lf 17114816747)) (node (node (lf 1548445) (lf 1116999922454822970) (lf 1548445) (lf 1548445)) (node (lf 33539064504349) (lf 806222407751811080) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 9445624766435030515744) (lf 53332690001951) (lf 53332690001951)) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 810740301567524904) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567457) (lf 103366106153020) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108012517094375590) (lf 999907975236288582) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260721)))) (node (node (node (node (lf 106663500726406) (lf 3195197) (lf 106663500726406) (lf 106663500726406)) (node (lf 11745435815) (lf 125356808994874) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 1153057307581481030) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056427) (lf 1153043558988234832) (lf 2056427) (lf 2056427))) (node (node (lf 927837190414786694) (lf 3391859) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040468655) (lf 6420241643651337650206) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 8707754990291166740488) (lf 7449862223) (lf 7449862223)) (lf 1859763)) (node (node (lf 1253513) (lf 1035935127282958366) (lf 1253513) (lf 1253513)) (node (lf 1564839) (lf 7379562419573154644020) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 7305631313796454940698) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224653533)) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 990890333842407438) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371950412022486253726) (lf 8707709976285125509168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 1117019161089736806) (lf 3825541129) (lf 3825541129)) (node (lf 12027736550504451858438) (lf 1153051258992459884) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9298226494919463764140)) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 1026915284315111464) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 5903651735997144842254) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 120409073901723) (lf 878307491996762156) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 1117018064799334464) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 8781541976481743814682) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 53328528793629) (lf 1135030264486920288) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 98417028759584) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 9445723854422925869104) (lf 141302345490653) (lf 141302345490653)) (lf 3490073))) (node (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115117) (lf 9150296715071022415900) (lf 15772115117) (lf 15772115117)) (node (lf 598025) (lf 8117261021547782684680) (lf 598025) (lf 598025)) (lf 140203773485231)) (node (node (lf 116560313417874) (lf 15302418576) (lf 116560313417874) (lf 116560313417874)) (node (lf 132503030833321) (lf 9298167911833444024360) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672278) (lf 792711605111881742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315)) (node (node (lf 1286299) (lf 900827139937992756) (lf 1286299) (lf 1286299)) (node (lf 12685107355) (lf 1135039062526099552) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766869) (lf 9445525687243228184608) (lf 139103053766869) (lf 139103053766869)) (lf 70927023611969)) (node (node (lf 88521357598865) (lf 1144052856904466556) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325087) (lf 990888683031461936) (lf 12819325087) (lf 12819325087)) (node (lf 134156258156770) (lf 1071960072789819452) (lf 134156258156770) (lf 134156258156770)) (lf 3326241))) (node (node (node (lf 112161730035856) (lf 3440993) (lf 112161730035856) (lf 112161730035856)) (node (lf 15906349229) (lf 1026930676672823324) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 792708306576998408) (lf 1925327) (lf 1925327)) (lf 140753663525040)) (node (node (lf 18143619768329) (lf 878307490923020316) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716799950966136882) (lf 9371810775139363586092) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950551) (lf 8781541969884674048014) (lf 16711950551) (lf 16711950551)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 846775145363636232) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 1071944679627030560) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751809)) (node (node (lf 8265006124671624741008) (lf 125355601035304) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241696) (lf 1062952878165819452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121016361) (lf 8191345269503022563398) (lf 8121016361) (lf 8121016361)) (lf 3391797)))) (node (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 15503515811) (lf 1135012668878323776) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 135804450734160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399517228) (lf 8707863122861712195676) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805715087) (lf 3424633) (lf 10805715087) (lf 10805715087)) (node (lf 11745419407) (lf 1080958479172468766) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 999873890375827464) (lf 16040714439) (lf 16040714439)) (lf 8389599349)) (node (node (lf 12416393353) (lf 878307491728326696) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 9298167918430513791028) (lf 2023575) (lf 2023575)) (node (lf 1117015867118911640) (lf 8117360110635189665818) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139104664527037)) (node (node (lf 122608365592731) (lf 131955624009812) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 1071955127135223822) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051105) (lf 8117459201921619902512) (lf 53332690051105) (lf 53332690051105)) (lf 3260681))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 6346391613663047041048) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 6936615357632695353352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584176538450182222)) (node (node (lf 1728659) (lf 109964249595915) (lf 1728659) (lf 1728659)) (node (lf 1369129474381430828) (lf 8265006128515753967656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 693632413309550606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040503)) (node (node (lf 981886983818403986) (lf 1116999921515298860) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1062934181703188506) (lf 1810525) (lf 1810525)) (lf 140204578824415)) (node (node (lf 35736342732825) (lf 136354744262776) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 1062947929088426016) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490593) (lf 8781713125362212110384) (lf 141302345490593) (lf 141302345490593)) (lf 3277083))) (node (node (node (lf 900812294115631238) (lf 3178845) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128655344124076) (lf 1026913084486516764) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 9445426594857286320136) (lf 745551) (lf 745551)) (lf 8855513644349823500462)) (node (node (lf 5838675991) (lf 138551552508028) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 1080990365681238056) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 8781442890692871716878) (lf 14430134471) (lf 14430134471)) (lf 8389615675)) (node (node (lf 14832345243) (lf 1116999922052169780) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 131956832239718) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 8707709967489032486944) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926620958785)) (node (node (lf 123708011454623) (lf 1134992877669023772) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1112518862144634928) (lf 17114325151) (lf 17114325151)) (node (lf 134156258156770) (lf 8781641074365243818044) (lf 134156258156770) (lf 134156258156770)) (lf 3309861))) (node (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906250925) (lf 1080987066340999196) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 8781442887394336833544) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023669)) (node (node (lf 1261038683667218440) (lf 125357413072924) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516153) (lf 131956697563180) (lf 516153) (lf 516153)) (node (lf 16711868569) (lf 1062927584633421838) (lf 16711868569) (lf 16711868569)) (lf 70926889361469)) (node (node (lf 34636831121423) (lf 131954483134528) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311917) (lf 135798813491208) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862871) (lf 8781641058972081029152) (lf 140202833862871) (lf 140202833862871)) (lf 141303956250817)) (node (node (lf 1859747) (lf 125355869470764) (lf 1859747) (lf 1859747)) (node (lf 106115691323553) (lf 1153057306910392380) (lf 106115691323553) (lf 106115691323553)) (node (lf 197920146653224) (lf 8707863110767084290118) (lf 197920146653224) (lf 197920146653224)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p28674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117c29b8d171e4f05242a884a908553c8e64a8c99193628b6295873b14593c3e2958a2d8b6e164a45ec26704d2372a3b1ccc51e7631923b0c4611e46187c3a5848b091a123c15784871e4e33dc6798ce307da1d8c6208761198a02a439f8cf10e523cda39fc5b90e7d1d86247848b19e622144478865110222a445e848708be16b43b0872f145a3ce46784a2d8a563c3a3b1c48f091633cc2468cf7110a223c4328881115222f4424874b090e117c0208f330b7a1cfc67887290b4e15342598763145a2cc426084450d9a07a428f473f890605ac29585930abe158c39f8f3d8d661c92799c74b198a106c05885ad143e28642da87289e4f1184791861f110a223c432888111521fac3a582af090e3ccc79d8c8307da0afc1418099013e106c7934f3b805a027404a4f278fd60abc243845f07da0afc141809901360274005800f18ca16b47938c931e73052c2a84f2798ca16b42458c950e96121c2da8f269e671184791861f110222a43f5874b0916121c799809f01320a0c78d82bf0e520fb46e48dc71e6f16f42d38a2c9e671184791861f110222a44248f331ab216b479ac45909653cce2308f230c3e220445487eb1e630fb4797c23d05853c9e2418aed00d229bc3968f271ad205146994f2d817a1cb2795c02d01460252794c4cf01a53c8e2478cf51b960fb47918f1b1bf2169c4434f239b960fb42438f23091637fc3a582af083635ac2d68887143225e45768df900da3c9e2958b2c9e4b184c1314f239b960fb42458dff0b32221c2da8df8910f372c2458dff110e050c0a48d351e4302f478fc5370275221e2478cf5090e117c2a8886710ca2184438888f1152221c3f8884d0f9e0afc16184b30506026404e809f192e3c6402181ce9e3b373c39d8dcc9e2f11846ff8f171b913c6e241809f1d0d3c662308d6b1ab23c5e135861e965b164c5968f159dba19ca789c455046612cc1618f119dce213a787c5b50b253c3636586c70b2d3c2e237846b1e131b2c363858c9e0f11c414f81fd04b93c16236846b08b63a02781c3130d2e17b2780c23b1cfd3bfe00080489dfb0a7404b4efb8466012277cc193033a345a77bc0d3073e03523dfc88f0f7d1f26335866081c3049c09480e10f92061a77ac4e10b191c5639d85928e131c2438a869a9de702f40694ef18b2a219a777c40308220c82776c2f305e2005a775c23304053ba615380969dcf21c43f84ee58e761e12771c48500f139a62408e689dc306340c883209dbf16a4259459590e2221a2c8c59508ea164276ec64f0c9211fa74cc6c707b23a623a3c6c70e8d0e661cc86ed0e493b6e1a4824a9db30c3418481ae9daf16e42b14845908a11a276ac82d10913b4e1e984169da322643ce4ecf8f4a3b3645488808d5b1ab436a4ecb87a61dc420e435385d2048c1a94ec985d20d4a763c30d06120692762c8b311611b5636283490da93b0e294818302493b0618c841c9d7f078c20d4ebd8f4a20b6454882c9013045c02e47f991421fe23fbc8b31011086e10d85ee8f231e443fb82f68f2f1e5c17b4ebb8d8a1b5275cc11b00b93ade270858e9d27131c34d48938d8a0d2474947fd87ba197a3e4c30511261f223cac7950ff90bde17382f69d6b3aa407f4e9d8d923a72759c79110160d42758c8251d5f228444f4ead8d621c9a755c1011d531e4c45141ab899e035a0d3c1a7063206aa753c2dd0ced3a9645487ce9d471ac431385d70d1e1c8a750c6b50e4d209e3ca88269d3f17342eb47b591421ed244ac6c50d563a7418586d48f671b14357833f0da91e5e3d980fc8cfb1e5c44a867c9d3721543d847b39d361eca74ec5cd0bdd3a6e45687f69d331bcc3a347ff8f2e1ffc1824e9781fa39161828e450f61225e44b8e349d2b088c32685f09d271aa436a4e918d260c823dbc82107e51e4e3c987b69d1f0bbc36386f30d350bf617682fc9d1b045c0304e8b87822af636f835185d20d4242ac8b310a92aee37387448e5b14c409d47298e5a1a043944a5b94b62aec1b78abc958b1ac4395868f0bb12b0e359872a87f30eec1fc85e1860a391441045db8d92087c2e985ec883f176c34185e08837107c184841a957f2b1455f875315853a2605e813a9d0f05ac0394e858d6e175a741c3470495103e0b180728803103c20083209d03138421e4e7f885620cc43ec5fd0f1f1e3c43e4e7d8c3a10ac73dc8831cf322644174e77862e105a26dc6c309b539d6241817100e50a3614683051ce71f94449c8a1100510fe210843e8fcf224c3f34e3385e603a4719424d843617c2123c24706160932738c095012e017c02e80ef07b60d1c7194e6f847a0af2736c88f10c939ae11d80489cd3183423f4e678c1211fa732c1ff0d35398e13c86329cc3043c0684e5f8856082472ec8330fbf21c43ef4e5b804e396614280829caf14dc23f4e558466394e22580210091020e03280829ca308d41024e4f80be0174726c3470489392e1a1841c912f19f442b88ad112d392645388369c8f0c143fa8e4591661ffa721c0270105390645387a29c7f229c3dc4e3d8f7622a43d24e3b91321f7271cc5450d4a1c0a43cc87b10f138de1dc82e906ce0d4271ac4b509ad38ce364821b064138c61ec86f306c138be253809a8cb31b1c32c8e2d844617ca715c21b0bd938a627580e70a3d2d4e36086c316a52c2e1dc83bb1615) (q (ReplayFast.packedGroup 6 0x27c7a981891a62052473a8dec9ea7050c04f8f1b012a37b4005814900e634c4693c46f02751d8e0e68f4b197a027c3b1817703260624243846308c2117c6f88def1a62187c24b887f1be6221e45387b91a4e049a3b1c1cd197a3c6c7a5809f08c2117c6f887631bda187c1f08885111e21942a88599110d3d461f082be997b07346e281cd1e9632f46b2838787d6052c0a184611be23d5c6f6861f017a14c4442813f111e0d3440c838705ea06aa65ec1cd1ea61d8465e817707d63d2c2308def1be2187c4408f51115234c43e781cb0b32167c6f6848302be14c479347639e961d8a7a9c1cd1b8a3d4c0e68cbd033a3d5e6b281451a613d4e0e68f531b893d561418e6e9ea707342308f4b197a05dc0ce876107d63d4c7aa8f3f1a693d4e0e68f4b08c212a47a8c3eb090e118c22f887f1102221445388a9111e1ee43e787eb1032219409281c7057e0b0c1c680b301ea0a0c17a82331ea2025c0168e7501aa324c26085529ea302746484cbd839a3d2c3b083eb19793d2e1358df0997b07343b1c76319793cde29b8140997b121c79d8c908ec7118479b84a88ec307346b244a98c3e37c20e6c461091e22f43b0876319ea338c30f8885111e21944418899105e2204454879b10fe229c3dc848f091633cc0e68cc5031632f42548143029233c42dc852b090639d42af80a90982310478bc455085112a6247848b19e6062c65e848d19ee05dc243846308be049405980010c26058c78b8cf10aa612a42608c41021e034a78bc1630a56120c73a881708fe076c67c83ed11ed12a622f85530aa2130425480d31a2f03d402341cd910a223c4328819110222a43e7848f091633cc0bb83eb1a2e33c42958f170286051465e80bd102e04fc67c834d0b5a0e1c0e682f51e7303d40684f17891e221444788651a2e33c42458cf307d6220445487cf02ee072c2d6881719f11d8e3b08177091612343b18193031238046e48f171a6621fc45387b9090e118c22f809f1a4e049c0a48e751bed349e1a682a70c26098c00680968ec71d840bb88bd091611843b18dc91b9635640ce861f1a4e220444288a9111e1f3c4328f39190602747a58143028e01cc2418dc69e73118430f8885111e219444088a910921fac3e7848b1b923d2c0a38dc7102e373c2d683f11e713d2e2458dc91e96371c40b8dcf0b5a0fc40e54f4b88be16a42a848178a56120c0b885b71e4d1d8e45e848b090e1d8c6b48f1707d6220445487eb057e0a0c40b8c951e3300b47a548178ec6122c6b48f1707d622f479b47638ec205dc45e8461033a3d4440b876307d63c640a28d351a72187c2d6888111521f3c3f588491e730734161804309653ca644787d29e330fac2308f3f07d6381c2d681cb1e1f1f5477cc8710fe23cba3b1cf510ec2067445e81770ec6121c231845f1e323be479c887f0a56120c45387b9054e3c3c09385b51e513d4645e876102ee06743b18f5107d63d540a28f529eab121c2308d3518a6187c016809d1102025c45482830fd60afa7a9c48708c23d4c30f8f4f192d3d4e1f5848d091e118c22f887f1102221445388a9111e1ee43e787eb1032049c09281c7057e0b0c1c6834f016a083c193828f01fe1ed43f24f51917a1d840bb819d0ec6121c6328f4f805a0a9c7a5c09d012d205e40b8f3907d622f42308f4b0c3e37e47978d170fd63d3645488609e731d840bb846308be3c6477c8d6710fe22044428149114e22a444787b90f3621940928551000212a477d48178ec2067445e81770ec6118c230845f1e72187c78c8d3507d6051479787eb0fde22a444787bb102e1f4c092838d038e02cc17a80f502e203427a4c6130cc13ce624185b710fe220445388a90fd63ce41f58f2e9e731ee42958177090e118c22f8ef9054e3c3c0938f2982863c9e267855e9e1f0d3469bc61304c6005423f4763891a118c230845f1c0a35b47a48d370c3e0fac0a2887f1102229c45487b90f9e04940e380b301ea05c47944761891e123445e848b090e118422f87610ec633dc67a8cf319f2338c516873b0c3e33c444188851132223c41788651a2e33142df85930a6e3c9c65e4d1788be3ce23b1c48d117a1d84245848708c21d8c6e48dcf1b9637345f58be91e3a187c51688851b8e223c4328f0f1ab216fc68b4f0f8916372422f85a90aa2050c0a38f211a4d345e2c985910a6a027c04a8099182700dc01a82ab1dde345a3b1c763091a122c2438f0f182638047a3c09f1e470a9c04c4f0f9e360abc394809f0cee28e2609c48d0ec6121c2df809f012a026401b8035054e304a68bc6cb03ee13fc08e878706421a1c3954c1398263044777888782c607d23b1c48f091a22f43b0848b090e118422f8f3b110e1d8c64b8f230c3e3d1c6494887917a122c68b83eb110e3cdc78b48879a2e3c3c23088bd07d6221c7a5861e910f37e42d488869e970fac79b4f398b523ce2443c8bd110e37e27a4c48d08c2117c7028dfb0c3e3d1e2d4814b110a3d1673685509e1f345c1f5848d117a1d842438461090614ac7878e091c0e187c44088a90fd60afc1418f438136003c7a0c61308fd3c3e24383eb08c23c3c39d8e051e7f187c79bc88111521fac7974d17891a22f43b0848b090e35bc78c8d691ada1cec44188851132223c41788651a2e3cce2dd85929a2f121c2458d69091a35b439d8f0f1ace) (ReplayFast.packedGroup 6 0x223c3dc87eb105e20643838177033a34642448bb90906121c16182bf05060a3c78c814318ce157c26087f1889610a2383cf3b1e5e319a147c20f09261254231845f07120e3417483270782049405a828e896f01f424984950922122415784870fe2308c7098cff1c3214ac51681a3033a120c25b870706c22faa147c3051ce60a3a3f8c07d092a124424487f11826205c67e4c1388c209ac30f888111521fac2488489102e304c6b94ce38ad61a6a609c3eb090e0afc16182831e3208cc64f4c0d87d63cec7978c9e97d70a9c69b4aab95562bc40db8a7380d229ca3f8c07d092612542488489090e1be42418beb19fa340429587f097d71be403e8c0d091212442498e1504d6121c23082a71e32327c50cc44b1cf922f60a181450ac614c469e44f1911e1e7a03ec4f11b9601f46e2848b1b9228646e386fb1b9e16ec45e4a9b9e9a212245ec4f11b8a12342458dc91b9601f450c8dc70df63c746e7848f19c6373445e8be917d6121c54d809f03263dc404c80950b2214d46094a9b9b8e35642d48a9a981f06747904a9b88c2114c30e84b3110222a44244a4f85060afa50cc4f11b8a123c671848b1b9212346e688bd00fa1be42438f1b0b6a3564241852b055e158c25b8dcf08360fc42d68aed00d2286225bca2d034612da42cc87f0c3915c645088588ad7109430a847e89e301f437c84f11be23db413586fd1bea303c6f7849919de3c6c6f7838709061be42b58e0302ee35941f5849919de120c2438f57054e3c6464881710ae23d9a2b5c4831c06121c6f7849919de3cec6488d6507d60e1c6018f571a6205ec1538099013600d42b585718b323c3c7b4456b890615c4034856314a214b42b584eb149d15c654c8a9b153e15c43b88aa2981f37d42db8c0d890614ac7bb4c07801a096a278c07d090e123c246848b09e23dac7ae8f331ede1be404f81930132025401b8035180e1c046078c0d1c0a3de47034c07832630146038dfb1bfa3de677782ab0b7e1cec3c381f706960c827aecdf70e0237fa799c07d091e13c47b5848d117a121c7ae81771e6635ac6fc8e0507d616a40a582a71ed23c643ea8ef9192d3cce246848708c21c046fd82a71e323ccc6494f5d80fa123c2788f6b117a121c79d8f5d1ad637e464b83eb047a11641618f111dbd3d763808c9308c23cce22c8e7c9daf1cec79944f18916123c03e86f9090613c40b58d351e3633ca69ac52b1dad13c6245807d09e234d46ff4f43805a027402f4e0382be14c42e085629a6b122c37e8e0309061be40b885c11ecd277e42887d7903e1f5a278c483091a123c03e86f9090e14ac2788cf519ee1bf467c85b70fe328b439d85630aba16340af80ef034a0f444ef44f1891a22f403e86f91e8605dc0d1819d09e21bf41f68d6b1a6a16b40a28f690faa21c43f882c31cea02747ae44f18a56120c15784871ef212dc20d8d6f182a305c69c83eb028a05c42b288f709a6132c7bd847e896f14ac2db873b0aba163436584b709e213343c38415060e0c2c7bd847f084a17bc15386649ef71844307869a9e8701f437c848d1ef61bf4702852b1e853dee2958f7b1e87120c24382a71e853dee2468f798a56120c70485b71eef05c42b14f758032011a7b9c4591df53dc60c987149edf1bf437f8df89edb37c43808dec9ed733d43808cf09ed30fac0e54f67899e159a7a5c263001a026a700c11303e1277e27887868ec70ce420a4387839a37cc24b8dee839b12342458e0080fb07346e281cd1e960e1c3b181cd055e11846f88cef0c3e12644428def111e219403e84a9081e37b422f846f1d0e34c40a485510aa61664260811302c603640f881f913be277419c81950ef6105a743c18b0ec3054474444a989063a1a03ec461039a37c430f8885111e219444088a90fd61e6c43f88a70f721d8c67784991bde126c6f98387090e02a46488761095237b4309807d1a62062c0a885370276004c23f407d8036118c22f81490aa6130411982bd00fa0494059804502c63d9607a80d28f470d3413044a98ec207343b18cef070e02a4648801b08c237c430f888111521fac43f88a70f4612646f7849b1be6121c0b585b90a56158c2af86b31eca37d439283ed0c220afc14184a89ecb1acc67784991bde14ac2dc849b1be63004601848708c61c1c39d8a2d0b1a05dc0ca818b096e01fc1b0869b0506183c7b1c1ff04c51d860e6876319de0e1c0548c91003611846f8861f110222a43f5887f114e1ee43d184991bde126c6f9848708de11c4241806d1bda1d8438a8df50e520fb4550807d057d1c562df87148ec333bc24c8def08c6117c0bb818b00fe34c41418149024e0d3412f44a98a56158c2af847f0d66005439286ed04c50e1e0e68f4b09521d840e683869e73109434d44a9839a3d2c3b181cd1e721d84254828319de126c03e83eb08c237c46f9861f0c26220444288a9111e1f3c3f58819038e0b0c1c480f504520d341318233001a016c64844a987d6118415f87eb115222042544f618a563d0279cc763039a3ce43b04f5f81ea01127aec233192d3ce61f584611be233bc30f849b110222146f988a9111e184c3e787eb10320afc1c4838d050601f41a682f504be098c0e3806900223ce2693c1511a4e01ca7adce3f10fd3d661a184149ea70bd41054cbd9dde07da3b1c1cd1b8a32f40e684870ec6))) (q (q (ReplayFast.packedGroup 6 0x12446e9819309263d1c6eb443781c201f424a84910912195c67e8cff086e062c65f84630286052467d84830b7214ac7934463891212542488cfd031632fc0bb826b08c6118422f870719f61c0430f887f110622144538899111e1ee43ee8865024a154c05980070982058c06b80d305ea043c7758c428e0f122424a849119fa205c73a8d0303b60fb4383443780fa124c24a84890cae34042488cfd01c2121c21b81430d3a33ec0a48f21197d10de03e84950912195c67f826b092634042488cfd01c2121c230845f0d3a33ec380861f10fe220444288a71152223c41b87eb10ca15442cc84370e7f1664392c1631c0110de24484950152310c21b8f311a0510de24484950152310c01084931a02124467e84870e761c542c8847d09aa3d5433285e308a210da34eca2d0e7d195e070807d0922122432b869d0326062469e8f1b0292382a34ec48700fa1224070809f1e36124c32b80950016349c7918e0f0292350232bc0e1013e01f424984910912121c231846108be195c0bb8193031238547098d3d1e36099c70587010c3e221c43f465781c2027c03e84930912121c04c82a7090e027c04a8099050600d401b8f1b08c2117c70c8c271852383c13587010c3e220444288a9111e1fac43285510b320a8c1908f51023a07da1f1c61304bd08b640f87f281c301f424480e11baa09a411643998b6a3c9a116c07d01c2124c2448dd7092a33946ea8487045a3d3c642428f8da61e1a070c07d092612542488489090e118422f839901c2382c70a8e1319fa35cc380814b04d60fac30f887f1102221445388a9111e1ee43f5881910ca0e341c4855305ea13041f181770e7212442448495051e33f2070c07d091203841338d7507d612242498e19092a33fc24382a71e32328411e82c30fda22643ce8e5281c30e6403e8493092a1224230845f04d603841f586570d3a33ec68087010296187c43f8885114e223c3dc881910ca0e341c485530aa20bd426085ab1a061cec392873982ae02f406b4725869a124c24a84891a022e540bb848708c6117c65f81250166184c06a872501ca0f6c0d2469d8cae12240ce869d028a052c69d469d8cae06740bb826b0912118434e87390c3e21fc4408885114e22a444787b90fd62064147c3eb0912121c15f82c305063c641198b7d051e315239cc3eb04d6121c231845f0dfa1c047088d3b0e761f2c09387b9114e1fa439c42bb80b60a0c11482ba8e73121c39c47cb983e0d3415386130e491ce615f82c3050608f478c8c9c8d3b0fac13584930912118c230845f1c1e3504380861f10fe220444288a71152223c3dc87cf10322194092838d0aa602cc17a84c101aa03d40e3465787d609ac24984950912121c230845f0d3a195c5ca8cfb1a021c0430f8881110a22a444787eb103221941c48551069a16642d58d030e76164c23e8a4f0e4b199413181ff03fa17ba34ec143028a052c7908d3a8caf121c1f5826b0926122423087250cae121c79d84890e021a7464e4725890e3cec1f5826b08c2383c65187011e7d195e30f8885111e206432b469d84d608b62308a1881c309ac1cc807d09261254244848708c6118422f8d71198e35dc380861f10fe22044418885114e22a444c888f0f721e6c3ee881910ca03840bb819d1a32052409381250aa60d34059800709820a9c309825f04c63c640068c67012e08cc034820305ea035a070c07d0912124c6bb8495198e0e646b88487045a038432bc38907c70d341c5c2a70c263d2a116c14302923c8468c40e180fa12242498d7707da35e439d83e307ce2ee41cc8d710922121c22f85530aa213042cc859308fa14dc29a80e10b6221dc43a88a11166227c458873915222a343ba872b151e1a7436740e1891234641f183e7090e12546638f3b18ce00842498d77176a2ee4248846308be195c1c580e102520bd411680b31ebe035232bc34d054e097c0348098896f21ec3e5439980fa12542488489090e118425b85990906195c3928e171c2633f46b986fd07da09ac30f888111521f3c3f58c0d02ee072c0a181451a7a14c405e84cf027e01e42b280d70d6a0e62392c5b5096d195e2e084b780fa12542488489055e12dc20d84830cae33f4663852b07d61c1c0a181450ac6157c65f86b3017a1c94376813e8e0f1244244849519fa14ac2498d010906121c309817111ee11fa32bc483055e106c2488489090e118432b8e171c2635cc37e83ed04d6187c43f8881110a229c454888f0f721fac40c8c0d02ee1c1c0a18145117a34f429880bd0abe01e409f86b307311c1e248849309123854243846308be0e241c682f50e0e14c469e8125016605c406b855714e91c1e1a6848317d5195e157841b09121c1c6ba83eb04ce12242498e190a56120c243846308be195c0bb819d1a7e05143f886f9105e0e240938e3f102920be1a68bea8fe3120c7bb46578b262aac328865712fe11fa383c52b09060abc20d8489090e1184135870707d6304c30f8881110622a444c87eb105e2bc40ce8a1d028605142af8e75098202743f88c54943b0fac24182af090e2874339817114ea23dc2af847f0d6618443924a1d94e62872578c2af149e2aae2c980990136003c5968f15155529ce5398af09827120c37c8f768e0f09ac2958489090e11846bc86fd07da187c43f88811106221445388a91132) (ReplayFast.packedGroup 6 0x339215dcf6b08e211bc2358dd50d3a17845f78bf302c63df46c88e891a523e24132806d1f0a390438a8c85021e07bc0f883e11f1610b441985951dce3e0c6ec84110ee6100c3c18beb057619827c5c10f0982036406983390016171c20b805b1edb0c5c1224715803602040c18dd30e2a3db46ec879b1d9a3e0a7c2c87f1f0637640898f849f13058c7be8d9100e202a46428f879efe006c3cd8f6c9f0b171c0f84f838df6188a7c0c01b1ed93dfe4168ea49efb02b47ae4f79885a10ac2608445021e034c7b7c00b00b93dae2f08f6b1ede32147bbc0a9081d3dc61388ad69edf006c0b1807300f202b41328d9104663db43cd87db105a082c21682f50982044c06c4f6d8466115c0244f6b99ca129c7a34f678cca178c2fe4e578946395a7abc0831eab1eac77382bc9ce300cc00b469d8bc237546e884a902d6321434e8dd31e36339400d8e75015a36441348233120202040c18e7092031e943d387db105a3b44105842d008a0bd426080f501b123ce703842a90b30cf417e469d89461a722f0c5e119ca027c4598dc51baa375c301885902863d541328e7d0896321479d888f88d601ca42cc5e119ca027c4478dd11baa375c3018f5702c63d9c47988590ce2240242ccdd51bae180c4478dd10bc2339404f8f5702c63d9c42c48f39ed621fc400827111e53dae30e8dd49ecf149c2918d29102e374a7abc5e119ca027c7a8488f8bc23c6c67245e19bae3d5c6c88f67111e1782737cbeb00b5223e14280a9190a3cbc73787aa8bc33d9c6eb8f571baa223c0d885e11a5202f469345e19bae364414280650c062fb45f88527100a20043d287eb10fe187c37d85e09ecf375c7ab8f639baa3d7e1348d909eaf223c0568f511eae3d7613880709eaf3754032860302a234a42938859900221627aac14300e13d461328f4f82c601c2447cdd51ba212a4642888f1e5e3d2e3d28f3f9d9a3cce1348f318c061872797c01b1cb13c9e24b849b1ba6064c6724e6f9dce39ba78ec52310893c5629381269027204c45d4f0f83f60812779c14f1de517860428083057a0afc0128023077a0cb42f083f69e0b22443204f038a4e2002780c7af116d3bf635d82fc9d87179421a440d87fe10326acc0af1ab1044600d8080820b041408883209d6f127c21e4e81894200e404d4e719e5a34a271ac2851c8538a60c1887115cb00040404a2d80220342120c603050a190a11fc23f04820c82459c4a100720252455c49d11550e2e1a684a7071522b624380a70132025414e80391bae124c6e248ab8a563ada454c02d1ce118463448610914f115c78048a18d9638a244cc48915e1222e2448ae490f7115c73f471589461c52438c0671d8521ae24e8e8089af1b0c26b485b8d8638d2367c6bd0d9d136636184d88e6f1afc39b47338d7e1cca39ac6bf0e6904ae033812a8253019c094412780ce049a092c06702490216032808480ff019403f408780ca021a040c06501010e1e0e68386902f129440b482980663c120e6c4890399207e2518a2c902720a440947af91421eba40ec81f10391f8640f87e08f87207c3e147ad903e1eb2402c8a91009002645480088fb722a43ed485390f6216a421c87b10a51f1643d87c4817322b405c4841915a22aa405c8ad10151f1e45987c6903721c440d483b913220ea400c8a710011e2e453878a907f229c445483d914e21aa234c84108d1201641f84689007210c2344801907a11a2182c80506091ebe40183048f1b200418240b98f5e02e2004c78d00111e2e3c580089dd7115c73e4e43892a0194721421b8d92086a55dc6c715753a563648e94849b1b241264ea588ae10aa221c421088510ee210843a8e871b1c3a147458d8e1d1225fc423097d1d2636387488bdf1b242f74e2d8d9238b22f9c6c90be517ae36485ea9c571b2471545ed8d9217b22f8c6c90be111062108440887b108421e45d5884a1752275c6cb09d50aa625382a88d1b1a3478148938eea224a5a9c6bd16a5223e5be8d9090df223c43742538022094c09f4e738066043c718c45b00b9381e416879a9433127c23f452f8a5e2862701c5cf002d380624e8eb685330a64190489190e222426e3c4a71df9356608d81f8981b02b42418c0c881b10345f54c298dda0982609c0650f361e94023808101ea05dc0f84beb805e2faa606c27100ed12a605484a897d700c41904b7d815a12a2596c305100622843f2828a8f43207c3d0415582aa1cb2578c44d095d2b9622784ae95c708ec7294ad78c260a5c12e4aab88be2a463808550855300dc1548096951f1054546c33914e70d0c0684a4f8676034250ec15701a12866296869a870f0e1c24884931c29201e3e681ca8fa70c1441488068f7722a43dd44f1839e012c27887d2917b22f40a4814b1a3122f66b881451a7522c630a8f62913f0c8401b829f013521867528860902f14dc0ce8816910f08f4025488187e21bec50f4865884611fa41bc2ef1c6120be4bc89850ea6260240cc865111e20c240bc13b0016025240ac6f10e8d1fce380861e8fe32b8c56b875315c91fb615183208fbb00b402d446387a2118c0d6436185de0f5c1b047cb854e38ba3dcc19d1d111e7629a84fb0b19184634786110bde1992383c5ab0aa1195e177836088c70c3420a443785ea0352070c3eb057d01f603e8489086e121c070849519ca)) (q (ReplayFast.packedGroup 6 0x356c29b8e89033e3acc2328601201e375c72b811711c6034c06884c10a9e07143b188f69d6720b4766826500ca201413c8dd50c4215042164e938936125424c8dd71b8a374c2108fc69c0f27d40ab80730156364405e8bef17e6021404082850032009c6eb8dc5093e184c7d68421002e11fc0ff85390d36045c7dd49f582ae0aec6ad817703023a2429b8dd28e5b03dc67286e51a52055c05e82bb0a621cb409f83d70732225e0d6830d01ca3bf2372c04100ca0aec6ad8179112e374c24c852913ea37442cf8e070f4a1ea43dd88051e5221c409381c9039602d437283b9065e03fc3d887f706a1381e15d8d5b02f2225c6e989f51ba2167c29484991fa2006400080271fce37143dd886d08b61f742bc8d9109aa3f0421e49f5912e374c0b889f50f4a1eec43880b31f9927d673a80ab1b2205c403c82650576356c44b8dd31fa2000c0008fe71ff61f0244bd01f1b8a125401382bb1ab605e404087a38f4a146e4168f94845f134c74940f7857608bc6728065190a0aec6ad801b01ee374c24c81811fa21e943d48f290a521eec0938871016a02dc28d886f100a1b943d18dd10b3e15e40e584d907723acc42b47a3857605c48008e748a37112c5f640f7857603dc117cd2902ae404207bc2bb1ab633940bc83991ba2149c64280f71b8a1274210806517de2fcc270822f09a213243d1886b0876003428d849d08423dec2f38f9708fd1e8e260852700360aec6ad84450a02141c2148831112e381c736849b1b22153c2a98dd70b561be46ec866b1dc9146e6eb849b02221e943dd8805024e180480787a2845f339464280f71b8a108415d83991ba240b4435803d09c2149c22b8897093608bc157823d016227d47418edb0a3540b6293801b088a225c24d822f205708f45f8c8f300912fb6416842a845f0aec6ad8179003608bc2e5807e845f0aec6ad817900362fb45f8842b105620d471f87a1024a049c0238049016a0f0407c822f1659225e15d8d5b02f204442e5cf7f0f4903de15d8d5b02f215a400d806517da2fc4225849502221e943d387bb105a3b4441d8047086610d407b83991ba2149c7f188050852049c05b86e50b96130c44b43998a5605c41cc50299e760f6c78c5027894a068c79d5025850a0212811c253002d408604e88a988b622a280ed01d085122a62508033087e22a421e501f8066108422d886a9cb3126c72c501d90323d8a2aac6fb0b561552807c603201d406e7ca8e5d1ca140662e88442a02f13842f68442a02b158c2af86b30dd21a6a32ac52b09c216d422186550b190f6637983d90e89404e1eb813ea02301cc800d00100f1403e13c8dd4a01b12940ce8f3aa01702ac804c27f00e93f6e0c0859f1fb5401e3cc8e491d8540167b18fd10f5a21a230bc61708fd400e44887aaa00309c40584fff82f204427fec27100f11f76055823f84e201d2052c02d014a0a6411f87dc9ff71f7c72847dd822a1f727eac11f1fa939a62958e688533025414c80969ff304bc13147ed853e1fb214cc3db05313fde2608f638b3e3d8a7fac15b1fe702f409f4ff18166001c06b8fef85ea08227f6ce791d493fae0e48fe981663d927f3c17b0a5204927f2c5db08853f8e29381790d3a04927f0c1fd06413f7e08c810906413f763e9885c9f5310847d44fdb9fa23f660e48fd79e521ea27eac10706413f4e01e83209fa312640c080809f9f02f47e6c4cf022e034a26ec4dd097d3f2e3048e569f93006c0234fc78c26395a7e1c4851f853f1604f840e85770aec0b1848500f209e415d4fc384f201e27e0c49f093a375c6e982851f7917560ff85d49f7f0a4412e4fbd8932060c0424fbb81a21aec0694fb98dda0d82795c193094a3caa7dbc0a3094e0aa47708f2a9f6b028c0168ee9894e3ba27d9c4cf01b13bf60688efd01a53ec60ff85dc9f4f10d414185e30cbd3d4e2608f5301b1080e7d382029f5f0a9c1314f2789263c9a7d6c53b06be04fa7d5c2730c653e7e24c8f9e9f53182450c4fa785ea03627d2c60d04e609727d1c11d03f13e8638e88658e1614bc432869a9f3f060c0404f9d890a02a47cdc27900e93e662538f3a9f2f14d434d4f95889210aa7c9c7110d353b0e2498ec29f2317342f64f8f812a00d41904f8d8c1219a43194f2f89363cba703c23d08ae012470384289f13046c02d4f81816604a27bcc52702513d8e291854e9e4f112421585e51056392421a4e6587aa195a099c1330a7214ec7328260915b1acc39342bb9baa0aec23088ad0152321477588ad015a3d8a456c2bb090e22b415d816308c237547be8d9104d218744418ed11cf23de47c08c84915b33944568f270326375c6e982a70922025c01c8dc4915b0aec45688b300fa364238ac73b0b190aee6ea82bb0e2a33940c4809f1f1218043018dd7094e0aa41538097001a00e413183611f1720dc3084f899baa1c54672809f02c60aec0c98dd3031234a429480671006165403882650c393e1637a83608e2b0aec0bb8dd50e2a02b40e880a903ae36446428f6b82221e947a3c7db105a09a411985e0920303a407680168e2b0aec0bb81630e2a3214038826504e236447bc883312021f7c0018e5092030aec0bb87bf90561dce72080808e2b006c038826504e23644088823312011a763df87a901011786105842d05ea130406c42bb8bc23dac23582bb1e8e) (ReplayFast.packedGroup 6 0x103a642c8471c8204425f9c17901012fbe2d484ac8fc31f8444445fd9d86180c72b44e595c6226421bc7a110a102e605c878c86bb1cec2c840098fb6002410380b3086d0aee42784ae833f149c40241159fba135a035cbf317de0aec6ad806b02863d7c642819f084200cc272846b08de120c6e881471a523a2405e8fad002e04fc0fe81ff04b20d7478c85fd087a03bc19081ad022a139c522cfbb0d3517f627284851baa3d7c642819f00d60aec6ad84831ba2051c69480bd028611bc0198421002e094c03880ab1b2209a40fd84450f7d13967af8c8500d6050c03c82790bfa1114039809d19ca02ac6c88265033e00cc15d8d5b083e08d480f8dd30932060452282851bae127c08b843d087e018427285e9048a0d0418481ad14862aa60df8aa8948b0af40428e410fd117f67af8c8500d6050c03c82791baa01cc0558d9104ca067c0198a45085620cc2ca878f1e62375c24f843f0bc608d42fe4a459ebe3214035814300f209e403980ab1b22099415d8d5b00aa015c20f8235148a10ac0df8f7b90663b9c1614dc58932060404247bf9ca23974215419f9ebe321403581430576356c6e28f7b19ca067c08b87bf090637440a38d29017a034c260842d1056390474947bf9ebe32146e28f7b0f7e045c672819f088a1254013806b028601e413280810f4a1f6c416842d09823d4c06982291ff7002c0304faf8a6e06b27bdcf5f190a01ac0a182bb1ab600b404e807300e211b423784831ba2051c69480bd20451efe6728027092a067c3df842a9ebf115c03582bb1ab63d7c2418dd1028e34a405e84851baa11b42358f7b085620cc3ef872d19ca3acc01c8d91002e09a41198f0e9ef701ac0a182bb1ab63d7c2418dd108de051c6948e8902ee11ac6e287b919ca3acc7bd4f97905a10a27afc4571ebe01ac0a18ffa9ebf0104035814305764042782c7ad10891ee624a844b0222066e75e842a811711d40458e88814b1ae417e408d8c263eba035c06b011a0294642802d013a01cc038846b090a099478c8dd5033601741538dd70c06111473e419b814a045c64240a5811a3e5c22b82bb1ab63c142418dd108de01ac0528039084202345f78bf30f7234a405e8e89033a065c0cd80171ba607f480e832109823c0e08c80d28f7301ac05284a11d66364478287b900723d7c3018dd7054e026c0bb8f029ebf3bac03580a509423acc7af4f0588ae4002401cf0510054006035808d1ff701cc0508d9100f209941198fc188563e6e41988350fbe1e84102800300913e5e7e18dd4814b37140528f7a8f73120c6e8846f011a01ac29385231a521ee46e940a5811a01ac0508f5c811b01ac5f7808d014a408464240a58576356c035808d09423acc6c881711ba2055c6948527014a374c0bd84571e0708f4752882b106a38fc3d08eff02490236035808d1baa12147818c851ecf02747cd4f03811a37542428f971b89238e3768656811b01ac4718c85005a0274046844510110236046826500d6238c642809d005a05c46e880a51ba6371424881571a520aec6ad817b0b3e149c033842b106620ac2ca878f107a3c0c08b8f310af6180402d8dd70e5e08a425382a71ecd023603588e3190a05c46e880a51ba6371424881571a52149c033808d1d663c646c882a71bae3b6e1348ffa91c705c46e880a51ba6371424881571a52149c033806b11c6129c0468dd704e2180c6c888010f323952046c46b00ea05c46e880a51ba612440ab8d290576356c0bd852700ce01ac23b84a7011a375c12f8603069a21143e18126814b3b6c80f806b1db602740528dd51e7712147cd40a582e237445f98bef00d63b6c81384a51e7606840528d911e32055c694852700ce186403e8fc104ca0a9c6eb8ffb8c06201c7984fc18c322fcc5f7806b1db6409c2528f3b034202946c8809d083e09a44ff4edb80d612946428edb007213847e084429f8f39741024fc18bc601ac7598d91047a21ea759c0a11d650a361e0828c9d6709c47594f9780d609e403a80a11ef723cc6c84ee59efe1e6a76dcc8500d612944714a3583420252471cdc5089628d413888e31b2128d60358a351b220284759c29500ea025c238800d04b928d66e288f38896238e4798e549053173434d46178a6a185a403c595100503de2f28a3480d701ac40387a5105a238c07b8d29017a20a207bc06b100e1e9441687bb11c633940cf80f7090637442938125016620a608b80d3098210b2035c8070f4a1eec4718ce5033e03dc2418dd102ae01ac0378d290a4e049c1a68117105a11c42158261088a003402e480781ee11bc15d88071a52055c05e8e89027e0f5c41488969d27009c76d480791c633940cf80f70906374415d8d5b02423acc4148dd3034e167c7e88fbd1d260004055806d10e236445258e3f0566201a76dc49501013ace67280f711c601ac4148e938576356c6e98fd10032009c6e28e31822e38c272bc83b08d120a672b80f711c633940cf8081092a20a272bc0f711c63394013882990523712703c4e5087927d62148763008d238e6728c850e5b006c22b86e59d4a20d43d08e6a833f0aec6ad817913ea34a207bcce50576356c07b86e51a52055c05e872d1ba227d47498e070f4a1ea47a68f29033e374c2cf8f6303921d8e2608f64833f1b946948e931c0e1e947a6815700e602ac03c80bd0576)))) (q (q (q (ReplayFast.packedGroup 6 0x27c8ad8cec9f0b120c7af4137826e3e127e3cfc70855456e8ac9155191d45660359153088a02a42238dcf22af00cc75c515580d611648a9c06b22a3123c84b514f84ca097283bc44b20ed45362478beea29712640404ec388a23b0a32bc6110cad204e0ec90d08cc70f14371835110261cd232ec66308ee19728a4c0bd0271163e271858ea28f34540c18d5ca28b1b7c38151438ade040a8a0c3370d4144fe35382f6a27b0ce47e9c6b505f91a8e3518fd2a0873b14821513b8dbe3b2289cc3dd0e9144de3a891358db21cda899cced0306379a898c0070251190e24d8642a06f1a7c81b471b8e36158a897c6e30e6d117e22f8124a25b0f4420c4fa7892a3e9a895c3a90ac9117e22f8080a25339e423448d591aa005a769c3450eda3b4a693c18902a2349c039800b08d602527eac3db1fa9449e35586d4a24b0e8c20d4ffb9ff63f32891c2a720bd424e0199092a047408c44c512184ce038288fc15f00f14476390869aa2370c843f6835504b541860ac90609eeb03d47ba511982ae01ca88bc26721d13d5679782851ea942a672090a8a18b12648624f6188423d8288ac1750906444e13a8078a22316a42584f81869a3e02887c4d50af144362418398a217184c33246438c86020a86cc4e121b1442614e80a12089073e07a81cea20f11c41304a9b95361542882c47b002d41f614e90449d6709c47594a21884241f2011c02302fa0202458c41f1441190e3d588910c8515ae2f585f10d1e22c42b583170a6e195a881c033087d440622c90ff891e006c2578437009143f62938179024d401e0108451200e394a87dc16904f601c203fc17903961f3c3e687bb1c82021403f845f21f3000409250f784ea05a403850f582963da276bc4a31dad43ce2f186458e5e19127eec46f1fb91f4e17483c30fa505fe0bf8110a1e32fb442450ef891a12c2876c35704bd438e24a90e2a1d7114c84bd097214d3e9e0138e411c923e9c0414eb3814201d42358eb2a1d30fac16150e78a4e051c0924a918296167c2918a90a1cb3c64814d0291fa9438e7248e41004e41dc04084d520fd438604a81f7006a00dc77750df813e43760c988b28207038c42d40fb82060c0407d50db8db21cca7e9c32b0d9d00ee01d8fd2867f1abc19f82fc9ebf057c7af50d98a5612742c64dd18036123c6e88046a1af228428a4aed80d22bb286ac01101a9434e25a84c49433108450c50d186861062867c4550959432624790c8a19b0b6420d50cb892a41da864c453095d431e24784aca18b060c08846a18d421b3a861c58507be1d22860c48302ea01e285fc6bd066e03743d741ab85da0bcc0d550bd906e199285dc455008d42e613a806aa16f123c04150b588a6115c5bd50b385da0bcc06b40ed822603b2858d03116dd0a8615082a5064142be0b690ad8e361582855c23515b542a642384ae9c5338fc72084991c51429e229842aa14b199c81740ed82ce03b2851ce3b0f79428621590839cba082a075c0eb002d03b678d80ec8e27179c221447588fa11d436486c70cc9155e1ed83d71e49133636c90430e06210445a4439899a14ba076c52b0a6210e423c84cf0ac21c6c3898f850aae06bc18a831f01da03a4841509f8ada216a84ecec510e9155e18d83db0aad426e229909988ae112464850979daa12ba296c52d168d425623e846f0cce18c2849c45b087d42462478cd4a11f1b24363865aa11b006c024508b88b2006c8184ebd9d7a390a15dc2bf00fa3b9c15d503588aa40d221cc4392113133c2b050879f7a421671e88708aaf3c9445882f10a5d10e60f9847d08ea155c38987770ed21dec32d84390a3114b65b385fb15b510e6364852d0a5611e421c831501e203ac841c52f03fe005a21cc4eb0872147a840c603091a20023e4c73b0f9141fe0bb858ea0fb00e44354d5995ca04922b3c4131ab110d601384348ac315842378566a0f7017402f82171c993f5602e805f042e3f5283cc7310af541de0138432a0eb09e4839c60d04c1206640c8552a0e3171c20581f8a027125c809506f890a01ca836c44717dd41ae17c80d0a0d311c42378357027e00441305067804210ca832ced50851418e005853102be11fc09f825700f1223e4478f1893bb19c44ee5061817a0d5c09f500b890a402a82fc4a71e31417622d806109fe10f282dc64d044617b282cc2170489087600b8eed043a0c8282bc0dd03760402374c6e90dd611fa82ac3c90e69414e15581910131414622384aca09f120c0b5855ea09b1b8c764504b879a195a824c6a50a961c0a823c1e7073e1062822c0390942025a821c6d90e694106352832f06f60bda55dc76707ba194455d4ea98d4203f475486cea07f1d4481ec3bf07ed40ee3258748a0730ef41fb4e578d421d5472b86ce969304bc1b04b4595962d242fb8b44a06f1d6c19886cf1d633ac41fb50359d4a3bac73c903388c2212c2575031891e12bc6ad8082a05f182431a4f0580ca060c2948f05010140b629584a308fd409e24684aea047356c72150218b3612aa809c55f0ace148437c9011900221fc30f500f9da227d2800d0131d113f7623e86329ebf14c42af4e579d620fd22dbc5b70e29375e0b880789bab14dc6e9c1571d11374621b84ac8e2b128c38a454d9cda15326c8c4a5032602523b9c773108d356e3d688509a5320044234ce5815a) (ReplayFast.packedGroup 6 0x3bb28e0c02d1dda10848dfc449180146f62cb84f90b2540463019010903b2074444512b8e72055c24185310c2a44ac8b851bba35a188a8dcc1470a9d46de2679170a23f120c88f47e187e216940e542059e661f8410251b18b2a18828d6d1ab058541a613a815d20d201e28d5cecd0fd51e36405878ca32302f40ab80d2a2ff019c8c8507b8a6e45fa560c35707651876134861c825b11145608473094212942299099013a3d0c206802d00ba0d1c83d824501260c7418b81fd035204b400b4ac1a362114c8db841f048e115c8d691ab18ee09a4216823515b6130455b86710cee09d4153806b208a0fac0348ac114be1dec3c1814b0ac232728dbc44521c946d686a825ca3670f4420a413587ae04d40d451b1888a114c84c90e5805a027487251af82ae4522390c14b0b3e2a444308f688a5f10e42af87210a5d10e62b184390ac146b62298c66a357114c6504ff58a623fd28d4c5ab146b0fbc0e54035806a28d28d3c42108ba233a8d2c46f08fa18d28d1c6c90d9600e42214c598a4e148c62c51a1891a122c710519f98e2169c6344fab8c1a3eaa6b6c48d091235b28cec5850b1614628cdc0350342138c05d810901e546662cd85a71b0d465e3648442a32b12342555193a1e2457a8c8c5291001463e29385231a790ec61b1817b1fce46340e581c9000e02d41a686df07720d441f0832f0762203417a87b50f5e03fc1158206a31b14a40bd81269c470bcc177813e8533168c2d68e22832f02540cb829886bf0d7c79c4e6584c2399412e518b8852462676a84b2a30f11bc23e8636a30b1114435518389be1a6a8c0c4a5032602628bfc0bd02814596340868f0bb93e3e7708f8ea2b71b2c0778320a25b0ce489651598c1a3ec4130513d8d62177289bced520413c1624c8f049caf0cc472b4fe3828e3f8a099c47d0265418e2419062a0db1224836505d80664172754c3371d51405e24e90168cab127432a5077892a41da87ec14721f903b62e280eca08f0ce48234bff84ee2ffa515c4851455204e1e888129a4f027c693512f877e44da87dc0ad21f510d624a8434a15f0f148974713893e1c4a829c5c5215d223e04e888ea09b0f148264dd7894e414a26ec53309b918562418dd687430e8489e45d58c2a17527e7cfbd1c7b38f4095415b82b63f3a899c49d084239a2887c3cf055942a6229906b88563b54813502988a6409a2bcc5230af1396e019845b1d1a108405e8017042a396a7fdc59d20f13dd608c906a9e5b1ae42eb4eb988a6379a435c42110d5396e05e8eb9021e053c05780611bd7034419d82449bcf43c481047fd8ffa196a6f0c23b040d37662958dcf8b72157a6cdc45b1d19358e2d384b09a5f056c7964ced804242ea647ced509552ffe3068bfd86aa097a515c28100e9289e08b8ffa814700b40518eb88733179473f413d9bb204f41cc8c8f144e12247ba4a27944e2124416813d088a10aa513c13d088a12ba502c48f21d510360168073111e11ac814413d9bb23784515813d1a5e0e646478bff17fa379c6768dcf02ee05e48998d630b7a046c0fb806300ba0d042068beb1b360f3c1e983cd140a289c50a82850cc5379e6f08399191e00b44044dcf8732323c6f08a2b13d204f403d848f1bd6379c6e74deb8066407c02e811b034d379e01390a9010137861cc8c8f0152358c0358deb0b4616a46f3910d1bc137ae1cc8c8f00d60274676848f027a34bc0548d6302f202ac6cd8a2b0966211c720883d0102021400c8027050a373c6f5901f093e379c21e8529221d28ae229806a827b055c09e4257802a097209eca2b19da0e6464791591ac601ac247813d095e095c2238dce84af12c41cc8c8f0b46407c6f3413d8732323c035915b1bc2120c03980ab1b3601e42988a2b19da45646b1848f108e39048b28deb050a396c0428dcf02ee0604210813d1bce095c8bec49d08fd4596424882d00d6456c6f084830a62184c50c8dcf22c7111c215515b8732323c5158ced22b2358c8a9c5a9091e12c4424882d214d403613880ab00e13dd622d8dce94570e64647809d201a349c6f38d631eea3c640ab80730906121403585c90b463acc153867314553dd61cc8c8f013a349c806846b094e01cc03a806b02be458c2e48eb3145609e43394399873201ac22a8f7522ca37827bac3991ac64554676809f22a62ffc5fe8f750982456c0b1811308d607c40fc80d901a606340c8833900160a6420b4f758732358c8aa8ced013e454c03584551e2e20d473c87a1109645f48108de7032636447ba81f0a2fb0e640b18d62a2a701ac22a91530b3201ac22a83991ac6027c8be88b31b9e12248bd517d8732358c2cc806b08aa064c6f3848b22f743c425651798cc615ea401c497100545de0628016a043122c810517580363f428b9c5230aa140ae23f8f3988463ce27b0c45720550e666ec916b1bc2120c1cc8f60a2e3120c0b880bd0a621ce4069856510b31ad442c4f619ec2433c8b7c849105a45b622a842a9ec345ac6f08483090e122c244848d1bce373c7b08deaa2d716a48b4c45522cf12cc7bfcf7f109127d600c89f4981f055c60751659ac63c6c8a9d15319d90e662d183991bcd458e0af81511bc216a46b151618b0a1d1a228c4510bf93a1e29b8e86a2bf168c259515ba2b6103a8aec60d04b9440611d9100990b123c6428beea2b7)) (q (ReplayFast.packedGroup 6 0x16543ef8e3f1c92212c2198623041612ac2b783710255137626e91d91969338e29380671db632d66f2842b17a309a43e8c70123ad137626e8e2089e3027c77444cb899613c478d879f195113c67da8671005a027c08d805b1f6a10bc12684a909e21e7e76a902089e3389426ec5e509b906860b181a087db027c1f644cb885e027c265867109e232bc22e8cb51b22179401b85f1169513c6217809f005a3cac08d8e2700b6179412684dd883e2d7a265c09f1f6a32bc1f6c2a723010ec62d384b287171c040a48550834307e428080d8825b3ed433841198d8a1472045cfd301b1012609691d1034201246d58d4d085620cc2ca808b1b4e046413683558e02188a08cc06b023204a68348d1c823301ac21588311cda3ca44158e3f10661f7c5e58bcf0a4e051c08c8da90b3e42e42a886f9076104660b78527085620ac71f8bd1179a02fc8cd827500f211c41aa87ed02320be40688011016604a4130435582de09d403c84711b060d52045cbd1179a120c8868da907163474298815f20d239d48b880bd0116132c2698fad19c50e2e215882b1c7e20cc3ef861502e2099485c81451fce133c7f842039cf61882024c4dd009231d46ba41c787da35e2025c17b1b3d012626e838b18ea384c11980491c1a167c025806b07d6052c80e84c1038e34fc05e815701a603d427841c78b3e05ec5bc87cf0fa21eec7688eff21cd012e0248e0d009641a469f404b82de167c0bd8147203a1304025879b0f3e1eec7948feb21cd012e1198c251846012c07a8f06809308cc2678171225634fc0bd8529222a01ac1f5814500921e6c3cf87bb1e5204947f481c68093012c02480f50006000410190a31fcd367e0a281c68717137463a838a9b07097412f84d103fe0d6434d4129869a04a26aac6030926201263ac42b04d208cc7cd438b89ba35d48868e0d071608cc123841f0ce22b6a1c5cc0f1a7e149c0a382331d4a20ac41a8e3f0f42012400090e7025205dc1c54355a3de09d412f825d02320d547f0481d8f06106a26ecc7709ba11848e98ca089bb10ac4198595194231dc8e0842b106239b4415883d1c7e20cc3ef8595194231dc633863909ba327c13490e518aa05ec294917902e24454267806b1fe205147f344dd894e328463b8269048e107c11a8e7d238a2b6c30082a70bc6137433b471387a61d221c6c81d071902fe26480be8343474409681a10e2631d4875848d1b0635546cf8db50b52459a6cfc48d091644346dd4d8398c231fc6c18d9f221a31e26cfc48d0b5212ac4239081181e313a63ac1a11b3e31d42208d5098eb06843898c751b3e43ac245842b1cf2212c81a8edf04ca18546d84d9f98ea129c0d08d9f1dcb00e48f64d9f9b3e477c6a54d9fa21a43ac2448d9f1afb10ac73c884b1dbd31d60d08c6118ea35f46c1d19318f535f62158e79109600e48f58edf18f131d60d0813518e91c4e0d087131b7e31f47bf9026978305ec294857a8e2706846a984a718fa477c6d08039232647b46dc46558bd2110a0d0d0330341137639d86648883122c87541a19dca479c7bf90271b1204d46b58039095e12cc32a848b1afa360c22084a100722efc5e085990b4e362c270873b08861c4c2c8858d0bd20684299853506421a6c369811909a2146205fc0bf09b9446e0b8855e8cab120c257848b0caa360a772d1e71dca40cc88d51ef82de42cc783511b9efe457c88d8edf1c3d446e7bf911b007212848f6c4e10886178c453511b9dbe222c6fc4f0784ea05bc03c80d901a63c1c17c80110176446a8f2c5e323c93b968f38ea5047a3b94419883501ea1f7c3d080490006133c1014ee5847a3b9402542038c2a05c41328202a3d7120c32a51e988e2097232ac4210ca9479e8f3903318d94206033908098d7166c63551e7a066479c8358cb4a3cf129c878915f195e08d409a8e7f192e178c01c91e589c2110a8f1c26b0e02180c30f51e1828e04a232ac65520593fce0ab8ff2a3bf43c444551dd84ea472a885c4a70d8e1b24153910aa3b738646f8841f0ce208d42f28b5f049a2b6a840c5272101476630191d2a3af20cc2ca8622a3ab166c7a240c18182005a8e9c2691cf9474620f809d145e448c33851cf85e60bb406a51cd8b5236c2702c48d09123812788c4af1e220af28e5c16f00e147267768235118d3b5676a8f94a38f056409f447781ca0c82070c26b01c104d624490ea820f041c05d80f28127025c2398477094a005c131809301d204d25bcc17b16f122a60168421013a3bb44545033885609a473c90331cf9471611a8e7e9807162c3c34b79828a3da2220c1a305563a02096c12d0882468c5bc8b7f0896300a5bcc455088e2de28d1c4a12345110609686c90d9611140168441081b114c2248c02825b1034229812d213145e664e859f1522051c7c191791e294396834806b152246dc64e47f384d61fca096c40d08a604b441987df0b2a3d0c7fc841f048e439422b91c19e66328a872c4a10842187413482351ca218041538ab703f64114740826304ea01b409b8f409ff3115c6504f4388ae31da206c453238200b4222809d00ba3d0c1a391bf081a0c74122440d805a111404e805d1e860d1c872840d08ee12943f68093048a0c5c0fe8ff90351470601684450842128477690e4a373149c8dc412d825a114c8e08b7b089630048e1c4210072) (ReplayFast.packedGroup 6 0x16ec38a49dd8e7622ce14b8f48911f418423e90ec90073b1439b47f38b7638023f6c453237d1f4622b844919351f0617782f104c50a563018e7c814f029c14a91808e7f062c70044e9807613a422142f98c06186a154c2f90641022e0898167099e022c15447078dfa28e22f0d1d7085505960b281f889e31b1436387888967180c7754387a0ca12ba1b0c6fb0e0d0d7600589f486ab167c8b9417382e642b2154c5c32111093e08985c302ce15840f983a101b109362dd835c83df11246f941a18d62177a0c8c737213a16ba0c6c117099e147a0c4c339064104ae2d684b281470bbc1788f24811f014c28f40498092023c222812b01463d0c0c48049011e11140518d27013e04ac0c68d3f18aa350422586031a6200e425090df087e411469e85e30506125c3208f3f111906360c48049011e04ac0c6844501463c6c0d0844b013e43dc035826b03de108401c84a12346437c21f88b3208a3bb42f1822302ee06441418105049a180c1278e0b0a4e05243f9823310fe081471f80070249093e03385291005093687b806b04d6383c11985270292058c038824f002e02cc09287c10f7a1f7c73c85e083df019c6f68df300fa149c76d41a180ce027c6518c9d0a4e43dc035826b0e02404403e849721be327a0c6c049011e1114051812b1ff10626095808f00921114051809f054e411484c40918c06125c8bf408f811e0244024812b1a4e34740c481a0811f012404f808f012204ac78d818903de149c87b806b02921c0421588311cda1cfc2a841898092027c04784a71e45023e0488049025606240478d1d031206340d0d1d91a8106360c48f1b1a762ea45d6818d0322027c25382a9020a10ac13488330b2a3e0c6a182a70c263ba487b85c71dde411400681f904c63e2c5a4408f8092064c048812b1e3606840f7808f1b5236b424b87d0811f149c0bb80670312064c04f840f0226058c235846d08e201c487b806b02921c04126808f049e005c05981250f7a39e4215424d80e209948228f19012e0e1c005800d2022034477e826319460cec1b082330dda29820f7cda723b2383a0d0c091009204ac15381a10a4e027c15484a70322025c005835509e23b84082816301a60344260824d05f207bc21444f18d921b1c3328471081d0d5617681130577058c06841ef83f201ac418859902921c047a241a1813e0aa478d81911b4e307c60d81051f6a3274153809f094e025c005816301a6034403884c105ea09942148233210502460958c251846012404f81a109e20aec01b80910226058c1aa81ef079e3e3a15dc09f05760252278c09f01320aee235840e834304ac0248f1b1c1a349c69f85271b56027c0bb840f02c611b403882bb0342023c2788ca121ee093c0358017029202cc0928fed0f7913c6024809f025636ac73991da8343027c207846b02c6044c78d8e0d1a4e34fc6128c23012e223c00580371942034c0688ee106760be419c81a08577012404f812b184a308c6d582a91dc20a9c04f840f08d6058c0898f1b1c1a349c69f8c2520be025c650800b01a60344126833b05f206860fc806b046614040a48a5c8257114c02481a102550a8e2608f1683430aec15184f11a4e3c6c0d0848b1bce36d468f87d18c0645fc30fc82b0855068678d8d2705760a8c278809f21ee27740d086030fa234846ca90810e0221fc7a8861e8fa31f446a241a197c22f8c6dd8d99094a064c2de8d91006a460438080370fda04740d086731b861ca42d38b5693bb3c6c6d88db51a8a180c3e8c2651cf90aee81982a389e20aec6df82a31b72027c6938f1b1a4636cc294859b0fa221248ca47d1a1ee365c0a481b11e9a1eec2a7855109821bfc089816301b23704069833f0b8e02cc51e8a81024a037475442a397ba2f7c04f84a503263c6c2de8d91006a46046d98037054643dc0828d970342370433987290b4e1bfc5ab42bb8576195e2459096857713c43e8809f21ee349c15d8d471bc605240b189dc8577027c87b819321be16f46c891811a8a381400c828304ca12bc15d884b07c2195a3e8cf1b1c4a387c81390df109637e47688e548caf07dc7688d1689e313c401c800d1a4e027c1548dd7094e0a9c32b44cb885609b43e84355812a002c068833903dd06862e38cbc8257012409581a1013e19c40e6c41f145d06860d08fb51e3631e404f8fb51a4e313c29382a721ee4604639842b18f61c040a491d51061068604f8c7d17be2f74016811b1f6e028c02d834106760682095c12b099632540e68354992f123465841cd813e3cac2548d270146116c87b81cd1bce47646fd41cd839a37dc6718d32992b325464b90df195e3c6c6f38ca8992b3cac25480a308b637fc6f38df8899704ac04f8fb5054e46048228c951e3610ac89b8c928257132c0958cb506ab027c78d90f706aa3d3a6a2c09f00ea11ac87b8d27032616f46c8800d1a890d561328d830856474c41986030b2a0d546464d83a3b232aa6a2c07508de11c42c982610de6399265ac42f013e129c6eb82a9054e3ba404c800d0312195e87b8f25106e195a26ec6cb0d8e1642126c2a91bae129c17683391f1d04ae217809f005a3cac08d84a91a4e016c1148fb50ce2093487b84dd1bce04aa219c26b06a904ae09591d91a8904ae24480670a523b6c29484891bbe10ac1348fc7106620ac73c8003000e))) (q (q (ReplayFast.packedGroup 6 0xa8c5b78311062a11647528e79232642a44258b99173e04ac76f8ba1172e207c0e781a485471a5c343854f0356284415180ab13ce006477685df11ad279e3e08e41091e0bbc17980811fa205dc4f38ba51e6e30224f3c48f1c8202040bb8a0d13ce29b6424882d22c5283617782f3028211bc3ee42a3942239040d5854f091e0a8c5c0801b141a0442151c54f035629b40ab854f054529b65078baf05472dc422a82a2942306ac2a7884714da28445078baf16e211648a64a119422055c5d74a6d908e06ac2a789e713db055c50749e78f822ebc8368ba493cb120c3ee454f83560c4418a8121034a05e424786930d0e0bc417782ed05e6153c05588c513ce279400b8019010239044238a110a821cac4f68bf49423123c888454f82f2123c5368b810b52051c2938a110f9a217c0e4854f01ea13048e74a6d82f2123c535c11114d339044238459095d27b61b889ec948f09c430a49f585e20bbc4fa4a1d940e0582508ce411c7e2b92507c311062a0bbc17981391f5e388a506cfd102ee2832151c5a9170e45346e8884901ea20b415191ce941b0bbc1798baf1e6e30ba505c809140a2e22503c2f105de09cc83949d985063c92485c4811f5120267598160839f057c574416182c210847768bb102c21f045ba81cf17b629ac2cc801900722e2c7e88e41108e116486347c188420bc41798e7082c32f2422381cf17b62ec417682f302c22dd43e08bd52042389408b8849098203447a681431ec51f062678e2482c305840d58bd482c3073c5ed816117620bb48108a0710922e2c7a687bb162a2f1c0a583551ec60dc4260918d0e722e8a0e7c16114d616645d887c117aa20245ba89d917921224227890b17de21244288f4d0fae2c546078bc71746052c293854f0aa213041bd81cf239d27665d8880916ea1f045ea89d900722e2c22c8a0785de32140bb8179235e2e8a4ecc4211dd920265368809089a242c0248485013a01ca485c4890f822f545d88b8b17de214417782f31215202653585bb1011242e3d687c315ca3a4c5d181771e6d20263e08bd514d62ec4349868706220c1c20e8be5203e38945e48501088e05bc5e3872707de1bfc59547c18b6a29aa0b0c90b0f822f941888307083a29ac5d882ef05da20245038a0914160ee41f7850f0a0214345e389d9141a283c0b081b91cae17244f2919d142120264048311060e1f0420e8a6b176202c450e85b5162a2f545f286930d0e0bb45e3872707de1bfc58e4a1d8b9206ae0b881aa9217202422c8b7482c316d40b08b1890130bb44858a1d1416111c5e4901f101105860b08ae8943b242c71087c106220c1c20e8bb105e20bb41798a1d002e2c5c0198e1e943b38845f282f105da0bcc04e8017171600cc0268bc9143a11345234a1d9c420bc4179801700662f24247801907de2f1c0df81b901023904423844d05da4534534817517a9242e53585011c491f065358b230f822dd44858501154a141417682f314392a9622a8b2692171f045918a6b1216143c8e7490b96ea0bb422a8739164d1f065918b1f0f82242c7108eed17b62ec4188831505da00b40198b8b035a2f240c084471549389608b91ce9c430bb421089571c3f111c5e4490b80aa473a3e0cb23163e29ac26087c10b822f523e0cbb11216050c0a387c11745242e5ed8bb106220bc418a82ed05e602745c581ad030240144858019002d1f06188831505de0bcc711813908fa06b404487c0964f2f6c5d88311062a0bb45d181a902f62a92591c5bb14d52c7e53585bb10130bb45358b190e720bb42808a0b088e11545e48b750066202258ccbdb17620c4418a82ed174606a40bd89e495d71a9c8a247f98ff20bda536d01f179129ae5358bb10d261a1c188830715d610545e38e7517aa16a45368f3b0e552bae5358e7514d62ec434b868717aa16a40b7906f0bbe28a2535ca6b15d602c458ac16f00922bb61408ee295d70bb4179816f022e0342574c5311c4529ae5d88a6b0b522f542d1910d17b529b617782ed14da2ba45938365163d2ba617782ed06d60dec58a4a6d85de0bb458c8b2306e22cc2535cbc706220c1c20a82ef05da29ac58c8b2306de0db45768a6e94d70bbc1768a6b162a0de41bb8a6d00d22baa535c2ed06ca0da41b38ae900d229aa702c4591cd538063e681c886b702f41ad91c68ba317442f64dff8d721a6a6ebce110b3e385a061c4df0185373e840884699c707fc67144bf81421502061c0c3097d36fe2228bee9b7300847614db5894a39a26cfc5ad0961366e24290089b0739e47ca43618a4e051c1b044518042124c2284d478476401a6a2c6fb05f10fa61f48f009a6719b47d5454184f6472a213c541084d34865f6888c9a3f114c2248df0806b129401a4d1795fa2adc2fb8b0099c7177435c86b721a91c3e387911c853316a414c4cbd8b56382a5a6c26f04b91a263448e9096972d345a585f7159932d60198d9a99633ebc09f4caf804e3c9a25fc4c7097d2b960bc8ae521cd05ce2678172992b1224828421d843a08841904c7b98523992627c2730c69059e29581671b9d311e8108c46972305ec65f4b8f971e2e4434d42d785ae0b3412e4a4583fe03945224c2582f2439a5f1d18908552f86382869a97bf126c294818320f12d5e0c08e9295030cfc06a488f84de223a0c4c2ed031127d614b8f248e2b) (ReplayFast.packedGroup 6 0x113e2278dc302e2133c8958d250a3633840138f051f86180c6e0451b8c2a39d413c8b30889f146c42488390f4a12445f28be71b5e113c6408a0d1aae2d5c6708f99013a417c0168e751faa36fc6db4a0d909212a46db84472041113e248844f20ce457c2568d570ade2ec45068ce0976734bc6924bb193e20122410c17b231a15ec0e481cb078a0dac19783f51042160e3fb8582975f0f4420b473f8b7a14dc39f4ba588aa3204223901f1b490aae1558e2e974708ec22b8ba522322e8c21588351cf21e844258e53211a36946708421013e36bc6ab902922be370c7e58dbc9747115c5988ba2974b115c2428049174736bc87f8ce097430cec7e94afd842e2bf25cdd15f1ab63f42208c5c708212ace3aa8ab295d70dc4575429588920a52127c4cf049d2e662d49198972f003c8314241893609021aec5b906b90ebe0b483ae971302f48004583878a160a061c5390185041e0178106970705845db4b7783ee308a2fec4930bf9282e23e9014832f065c03548b18dde11fa3f9c1770fe5205e72086e2832f42a40cb435d8a56413a0cbcb8919162ddc0cb8d5f015a11546f4881719d60d744584817891e2e246458455095e2e248b78c8a86bb0a7450541979712322c5bb81971a560d745c181790ee5065e5cb8d5f032e0d762d185a9163a44346ee419782ae2e246458b971abe2ddc22a8197014233ac5cc90c6832f2e246458b971abe11540cb90c722be33ac40b8b1c832f2e246458b971abe2ddc22a8bf917ee2124425882d1da23c5c2608b9919d602f439c911906ba034c235833d032d2e664238e411712322c00d87731fa205dc7908b1c972f2e2464584551a4e33ac2478b970b3245ea5cbcb891916349c675801b091e05445bb80ad08aa304c4168f17171f13040898ef297132e3c5c48d5e971f104c6758b991b96009c5c78b1d08a6123c8868ddd229a212442387bb1c822b945cb4b99971e407c58e4b979a56020405e81570a6e05dc09d4b8f88a62e248c98d5e97133ddc2378b97108e2e3c7208d2b171205dc6e94b97882643246754b8f8152058c087841319d6211c7208b8902ee060c0f885bd16392e26054841319d63a4c7398dca8ee7123c00d8773219d2e1e05681631eb92e0e7598cea970315bc58e4b779b2e01ac0248ceb16e71154864801b10963b4477d4b71893201944004b2b9ede3bf2208c4111f451f2625187c8963b2c74854806a964f055c0384a3b909228ec4234b1d9bca01ac58e8b2a963f114c5f14b1da2462c72528c17914a12c7658e8ddb163e185258ecb7119d22c7404f8d5d164e35f40354b6f84f218da58fcb6f163d2dc68aa8c8896df2c74035861916622cae674848f16552cc60508048965743ac0354b27964e322221bc4af086e3f2258ecb1d165633a4502806a965712142094b2788b201aa58ecc89163a3654035845520d610ac6f28e791096222c2578dc9091e41f46744b1d991201ac22a84e5047a372487f8ce9094242a458e8de4964b3b4470247fd8cb61ff440a4b2387e204f258fc2791bc52c767748613054e0034007847f013204dc7924b1b89364092443c457110d2c6622590f0884f180c766882d100a109c17c46418bca180c2498640962f0e8c1c98260962b19441ee874487ab0f541304b0187b60ab257ec3db22b52ba63a78b2e95671d343a98b30954b2bf457c85f5160114ee166905886b714ec1ad4a6f89d6146232fc4a30cca197c39d867694db0a1415f4a5b8a6e10848be4a4d85024302524c1631f8528ee3dd8e4115c9287e0b7807282ab062c0aa49dd89462772414c5330a6a11f4251873b0cce4294319865b0e2220a250ec1cb06d60d522e9c21f0ba617ba371c1791d25160e37183508afb160c2be847e9437120438b90a49427058c0584a1182be3032506c01b2295282e822845c93df14dc17782f313dd28260b089f382260aee17682f3057527c62428fc493bf1824240902c83ef0dbc0b082ed05e607dc5c181631cc1104e759804883ef277c5ee81f71d662e6a1d7c2ef05da09ec1d741f782c2277c5ee80ad091e006c4f9882b106a39e472087a11096020485d90cf02ee03d42cc81f703e2104c0b589f093e7058478b84c102c642ca4efc455055e01245cd848f0036277c04187a71da208cc84649df85060a144ef49f1986e169c61843af880e0eba4f7c18b0281028e14180a2811b0bc4177808c93bf0bc41778f2518690a8e4ef81ca839f0bc4177907282c30dbc34b868702c2073c3e089ef0bbe0abc0248311060e202413a8415026a0bbc1768be907d62c6c59282a3143527be0b081cf0f822ecc5df84472065153e1f588cc839f073c13a854e839f073c2a7c161055e27cc40441cf82c228242a782af06220c1c20a83130486099413c8a0b047a0bbc17689ef13e20d940e74a0b97ee27f622a90328a9f0abc1888307082a1a5c3438b7316ee099c1f589fd0a9e286c31785de9413058415780b113e70dbc0b082af0091279e1f588f693c7293403489e2903f0574507480986260c4417882ef04b6098430982ac8d331a640dd81b314dd1a6652481b71475153e17782ed1412284c1b88a1e86df0bc4177907485470dbc0348a70839f0bbc1768ab314b601a44f9416182c21a5c34986870d3220245058a1d0546073c3e08b8f14da1a5c34c86870d261f0444c8b8e839f)) (q (ReplayFast.packedGroup 6 0x276484548098c3219a40fb8bcc811b023440446918bea26fa2c5c58b07be03bc3a3869109d520861e380dd0ffd090e6a882431a9d207621285dc90271bdc79c476188da18d42ef4683879e0b3c20e4655879e0b4420e45eda086226a1e0c3c106a1166e3cf841e8a5b0f4c3a3443787a61db420e42ab828e2942049c093073a0e7c038811705562cc40f48093073a0e7c1c7807908e202c4167825e86a71e0c33b433d891e10da110c33d03fa088412d433d83fa441413042ab8f3e024a12ac46d08f618da0c8c6d90ae60f2c0c8422587860d4a062c573079644d2049c33d0126031418b89fa836f23fc00b418991f2005a062c0c9036e03140f48e74818b06dc04980cd083603143bd82250ac103160db80c50126106c0c485c114fd06260db80cd067a16640c441b790b203240628093022e3a0c19f80cd067a029412a8a7b1516297c53b8ba30a1e06da12aca890bf6297a121c59f0b363532112c1eb103906de2a28a7c818b050c0db847100f203140498143036e11c423d833d0caa0294039822504aa45da112c1eb08361e043c1850f009a1d8429641b7844a17b412f8225012617b406281eb08361e0c3c0833d014a099417a826303f6397c222852d022e090a0c4cfd30ac10316112865507a2024c08985ed031221640628e81022e050c8a4833d016201cc33f80a51452285c4f581b71465031608982250caa0f4442c809308360624062833d014a045c34182ab0092003c242909517651a0e0a19149016201cc22e909b0cfe28a45128a1513d206de1ba81b71041031608b88590caa044c0c48093067a106c0528761018a0cfc3c240c58efe11742f880c48cff11ac23785928cab024c51145ed81260cf41e789fa880307641e881a885230a440fe910504c50e8601e849f0ca90dce0a38cba820715dc081421f843e2d2c2fa85fb15bd0bf631385d683131b1c1e98188843f2d2c5b685f915c103164fc8b4481270cf417e86830cfe03241d0833f014a08941768093031210041e980c504ca204c10f8bbf0bd9087e50682e5043e2ca45428b6116c62d941b9874d0279087e10f8a3093f327e42fa85f915b927e656c85fb16c1204e19e82fd0d060cfc05282e10492204c02c8b4716be17d45b340c587a60cf417e8683067e029406282e105aa092402c8aa5102738ac2f7849f1165031606483d3067a0bf4341833f014a03142f785ed093e22cc16d8bbe818b283417282db00e1024e19e80c5067e029411288130432024c50682db05a2301c19e80a5067e089440981fd22ed087e2fb89f6827332c409c4093843e024a409c01508f6204c1648262902700540078813044e0b445064813844615ae23d84cd802a098a112c33d079a029417e833f0742032433f86810312412c0fe89f914460a441128473001e11b423c847b1d12097440981d905b20b5401b8227035a1f242b54225852207f44fc80c9018a033419e82ed22ee08645f58225141a0b9416d825d08fa3a24409874b0ee21e0c22e84cc941b28345b34a23867a27ee089841493f30cf41768421007645da049c22522ed00de0fe8037012513364fc89fb0bf217dc53c8b0d16a22cfc5a18afb169e15241e4863d0d4a13324fdca230bf628da4fcc9fb13f217d455c8ac914ba2b445698ab5158e0f2431e85470d3e13361c284cc949f13f421f84ea843308645db4089842e022458047e390161f8a445cb2b11162c745f38d9300d6293c6398455226d2cae5278c7322da01aa445c06b149e30246a48bf51116363c86e8bf6949f30246a48b2b19a63cac58e8a4f00d52cae0358be5163a293e6048d490952364c5f68de680c7018c7b78a4f16552fb66048d4917ea111422391571b1d2f960358bed088e2f925f6c06b17ca123c5f6884915e130265fa8c091cea364a606c1791c523802604c06b22a6334c0248f3b17eb2fd4035809d19a602a46a48be722a6364a5fcd0f122992fd60358c7308aa2fd404f8bf7940a334a5fac06b17ce364c6be8d4897cf01ac875848d0912122c2478d991b1e2c74669842113be01225f2d01f1b1d2f8e0328e4110020204290907e97bb1eb48ba4b1988ae39aa445c06b18e6222c58c8c7297b7027403a4bd583022c6a5e3c48f105639e47208e4910963a4c865856f09592efe14b83e2976f085400b4bb3894e399a074ce9907be069c0d6881501d204fa5d8c60d04bd2e9637a8e64974708d411d8c7888a3149c03384508d2b1a54347853c941b2b6c2fb8b5e9043451c661479f82de2bb23b0c3170612090a385c2790c29113e385844f1b7a2e946d7470b8e1636ba38ec48f14764532385ca0519c22ec46ab870b1afa36da385c44f221a36f2312c70b0c4a1c748154167899e059a28dc5a91e69113e3cf8db71b5e166c4108ce10ec234940c18a0d0a36355c2278da5164b02a47394761817a146c6ab8163104233843cf8db71b5e166c245876108de3ddc640801b219e1154424884b105a403a506c77319011d8628d8d570ec205dc4108ce10f3e36dc6d7859b089e36943b98e5b190120866d7844f1b4a1e7c6db88a919022ec46ab859b0916433c424884710a23d343dd87d710422e8c6924821907a148c0a3882106a91e7e28d8d57176212a46d78ce11902122c00d879f01022c943d3479f82ee060c5d9451b9b5e114c8c9444f9b5e111c227879f1b6d) (ReplayFast.packedGroup 6 0x5bc0ba415d95f6057458044b18b5212c20bac46d2225057657d82af08da1084223804919f2444c247817502ba37f469c8a3b22212c061578a31027a106c1f5897e95f728c421084471add2bde09e8421028a052c2238d39236e37f2518c42115ee28c405487d0946328c42278af7084202a422e8247046a2482518c0ad15ed09f623d846d04fa28c211fc44f08da08fa579c42115e52bde2108aeb15e7426c8d34aeb88da3dda570c8f712c60dd44c14adf81562c9a56ec0df066e3ad43674ad9861a3b02485c53112150e5e00a82608283004c09d839702812b4e24880270302020455ccfd71ed12a9e22a8de68f931ac48ac4477884a380a14dc29b0f910d1e1a38476860715b47628855226a0c0c84f4aa587a2074c20a4a9586820b847654a898e9a1b64824472b8dda1caa542c6ab0bad253e4a7875b1299030634f90370d9e0c0c755402f805e0302072c0e507be16140d48e991fea172253fc0dd077a1ffa53ec69f0eb21b3a164c3cf059210723cbc3290d4e0e0c3cb44d98eee13622adc55b15850f5e09783d7075d29ee1d48ba0904b07847ac467986820b5420a45df86720e7420a44d781c615bc3af85df06622094757857109ae19e43674a51a27605343e28810945b00ec22146f18d860c1442984da830b048c0c24673865244fa316c1230c5901b613a806c8c9f09dc339464983d2392a316c0dd030901b617283d30ee2192475f90cd03b618b433a86f10ca2193c0368d368c930b941e987710e363afc86681e903b618b458a87450c9228b41314a4f85ca1dc433b462d8de63a6441b87451e3e14dc0098edd0c5a19da38dc339073a105a387cec72365088e32d82230cc11b262e985ef084a005a258c48f147612c2200c0e508011ab65288a4e8a2f145c356851c82331b2c08c4477842e11da2e2c5c50e3514be22d85e72205131e3018800873308d41cc4439887214bc263870e88771b2c364843a94f32d6c5ae875b166529de334902e94bb1d642a28aea94a3294457a874d15e529463aa87511609293e5848af70eb62c1a51bc71904ee4292519c3cd079e098a514ca29198d28c638686349453108409a8cc4944b1c143888f388e1b1c3438f8f38944707f414f915c813709e430684a7054e457412f800d002a026c09b88f8942f12140ab911913f602c250ac6e91e7928362d28bde9413039c527418587863b240c284b7896e2042503c3d1035927ee13f8ee293f3174c85e49f384d2222a3f8c2690fe127b663d863493b3055c7e148f98c1a121423f48e38eda1d1245cc6df044922be0c190c50a5238f2442d085218921161338196903f111c4158e7921c6212c2cc8c9490130124058468d9c52217a15ec2bd0d1a344c13482671a361e7c68a47f1847a3d5215ec2bd1a3117a601e85e9087d0af6229842b10663b9c3468d13046a1efc0fd9033057a346c3e0c2830f2b09e48ae4697890a3d9a2a6c5231f061bec2ce854d11091a3634686968dc31c042f046979d6632dc8a88d188d1b114c68c433da1fe40c4257833d045608dc4238e4101020f1c06e8b2c8cfb138c0d2467b991e3a92303cec50dc219f43038734832315140dd874f03210bce2a4838305e5177e19881b5207113163af84c489b30d1475d44c58662070c75886a088ef0f6c23b410181be04021cfc39f225903c62bb83cb020644d442988b881d703c407540ff81be03fa25ac0df096a136474d80fe875f0e6c47142f38d4a0bdc3fd8795108622bc262867b0e0506ae2468d6280fb06ac346807c85e3180c24d8844835728243e0806b075e2e0c30c807d0d2e1a1c18882f1062a0bbc176827b0bbe0bcc5d481ab1d66096c5c981a502f227ac55382cb04022a520d5c07d04f62e0c0d5816f1836051c53142f385de0bcc40f815d166204fc2378076875f0ebc03e47c193e601f47598a0904da1a5c34386190bbe2e0c03e8311062a2e4c4f681a5175205e41388a9c8e47006c782468d940e2dda259ce41218909262dd8ef480fb27cc0b08bcc805b00b413281cf00fa00b4132808d0ce101f6503802d04ca0bc41778b77141209b4035825b05a61502016c07d04e201f401680ab05e20bbc8838074805b2824016868d00fa1a5c3438313060e12cc75d85dd04921c8c13f8d168e4712cc5bb802d0c3219ba259c72300fa19b45bd84b316ed1c8e01687c10e462e123e0c02d00fa1f047598b9e8f8300b48808c268e4700b461381f702c201f425487c1075e30cc6088bfb0e02111c2f04693957e1fc43a8875b0eba2d6a2bcc59f0af11766142849b1ead028e2f2898e80fb00b41b78670805b0dbc5bb89f5060e0c4c016824b0d2e1a1c03e80a3046a17644fb40a396ea40d45e6407d85e20bbc03e8b75179a058404f88f9171501f61838313049608d434386970bb201f4222845d08423bb48e180191ec22dec05190b080fb42d4565402d805a2024209869300fa27d45c5407d85de0bc44ec807c8d2720243e086970d261a1c5e48c01015619ac0b08c150bb212a487d8c050e462fa437f8a3280fb408c4fa8bcc805b1f04016807d0c3207dc4fc407d8f8201f4054816113f33004013849513f501f615787c106260c1c4fc807d048a27ec00c91c893f7028c4f449f98d2e1a1c2eb827513fd00b650482af06260c1c5c9802d013a3bb411a8245118d27a611a8f5691f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x754595817d064a03244af417d81460a2c59682e9069a0f845a5850512360ef42cc817d227215fc4d580e3056624fc1638351101a1ebc16683f10c9e3022159c47b002a0994130417d85160ba448d83bd07c21094210894111ba01a449f82b307822034407880b0fce208c1f9817d041a084c2f9893282fb1ebc0be82888517246c1de8b4b07c2166431c864b0ca224cc4a0821311ba01a449f82b307821f8c14541d586d61b7c17483e101461d6c5968b4b0a0a039448d83bd0b320cbc0dc80dd03aa1ebc25bc2cd0c961944499821312810b3610680a30b32109421085f31266084c1088941126e0f7489c82cd0ad20ab403d8187096e0d42282c0a30b32109421086c10d8624cc4d5864b0be615fc18b874883ab028c3ad80e512360dac1de880d157903960518b4b165a0f842cc83df168a161481d8651126625041ef858501461d6c5b0896f168a194458584210b1640ec5a989ab03aa0394051875b04260dac17488ef065e037c5ef41bf8286004c43281bf0f662e120dfc8650702028c3ad83e1084a108c2cc8b2d16962c9c49986c109a214142768e8f11de26ac4b7832f037e037c17483b901fa1ec43fb87ff1172084c48d89410ca22d125efc7af101a3a2a5e6c3df22c121960a180a307c2004c06b80d30f662cb421081170a1e21925e4c51100c12dd65ba897e978f004c06b8b858a160342343c6870dcd20be5c2882e976f14144724ba384ea20da5cfc479002604fc5b0813a96972d2c3ad875513ad2e6e2128f2c971726cc3af89cc970b2e144dc875513692e163af875713a92dd64e887571365025e49c8069119d02560078473012a025c32890c2950b10945424b6d939a27443a689ce96cf1d4c4e64b658146004c06880d703d6142c2b24b3f88f6005459f4b63802a2b5a039c46d00e60b6403c42d185b60b4212bc47b04ad2d862c28e9896bf0b6c23d801505a30b4412e4b27884a1084593419b83362362341c42508420c2c1a085ef14750e56051847b002a097413086830ca20e541a28b5d96ba2d7c4dc874d136d2d7e3a9875913ad2d764e989d50e9e26d25adc38f04c118b648988fd12d218b44744b51802603525a7c42508421934716493d840224f2596cb2d13a61d7c4db4b4b93aa1d444e94b4581462cb43ad8751218627525a1c0a3130626043a68759130a430c4bc4b3f872a0e941304b3392560d044bf4b2d8eb61d744da4b2b91de1d6c4724b29931e086c4904b278c9617aa4bec30b1ced04f62128421027a25f2586c5fb137d2c2621284211376086c4934a3194622732373c6c70dce3ce2348c69113190806100895a960f1174582c05501a92c062fb85f913252bee210805708b9253e4c989950e9a265a4a0c94f128124de49b892e8337066c4634af7884a1aac2ee4af18a26016a51dc9cd138a28c62fb892a8d0f0c1c3438eba926724cc4e44a2b932628a62fb898e926f247c3ad892c9267271c3ad897c90cb426c40fc97313261d6c4ca47c193a227343aa897e8b33273c4e6875b12fd15964d989cf0eb22732269c47b002a09cc130435f93a21d444e7423f802a003c00988d4828311e40a0419b8bee23720bac47908e646f20aec59912260714486413d8436247a051ca3108f2004c0ae8d79185a30ac0ba819b089e028c0348275027a106c1f588f7028a052c6a18e11027e44ac269835e814711b403c816f0336113c0ae80a31c3628c46bc813d08360fac13589368337057405181751662340c2108df508f6005405587d104e20974141819b1c8505d6236807504e211b4039807502ba28c46bc844f224a23341f590b8814705745188d790146366c5158565047e113a051c42102ba37d4212817501561f443e0866908ba17ac0518e1c8f8305740ba827f0f3e30ac616847b08da109400a84730c6618d4358886518521c9a0bac279089e05745188d790f3e04f420d83eb02e91596236807500e6366c892454f8736098211fc54f027906ee034826082bb0574227823f1b36028413f900b084215940dd8cf90f8239e4425906d0c2a342a0ddc15d089e08fc8058d9b0142159421087d1091e207c64d87c1105620d473c8e410f42212c0888fc90376433a40fc15d089e08fc8058d9b014215943e084210fa2009c5cd847908e620ac41a8e79103e39043d0884b19663a4c64a81bb19d91f060ae844f047e402c21087d10855159621087d1146228a42158a31084235bc23c8473178e207c6c3423f88420574227823f01561f443e0856508f6005412e8f71050641ac2158e091d7a34423e0c15d04e2113a312c625126e0db44aa462586ce0d944994599837606e44bc439788f60e5a11fc15d047d1596236800f08e6028404b807500e60b14128827b119a232c09e836b11be05c4394415d9462057457d8a3b146205742108d6f0912005457888471c82159466885990d2e31c22ccca31084205742728d6e8acb009c3e090b682bb05741578677026a28c4157815d0f3e106c09e83eb02c211e423684730842305c580862502e223dc2b2856315ee13042cc918a9603108451882af083604f41f588cd1bfa052c47b806902eb099c49b415d82ba05d43cf8b0082eb28c40ba8cd115f6264421088db013a11720baca31084235bc2448afb08f611cc57888471c823e9c71a8d8c82bb28c40ae8175147740cc6c541759602) (ReplayFast.packedGroup 6 0xc14429885b12f61adc4ba4155812e010c4c281550d7225ea0aac6c705da3ce48b2897a829b2c9c10040dd812e037407280dd029a079c281801303d6034a0a6c0dd008611e421184730842053418c831107a60f441e6825507f626e44b8891d0b261abc2758961135a0dc45c0414d829a03741a2841702aa06140a682770ced061606e8af7008611ec00a8261037e270a0aac14d01ba0d1420b847b002a0554130839308f600545ad8b6482ab053406e8345082e0e8c38d8b64829b05340218b5f13a20ffc06e8345001e004c0aa88e30e9206141488688830b11e4239818f0b1d055623d8b63058a13340a6c0a300862d7c4e8840708f200540078013084220dc74c83d9052e05540c58ad71f4a04ec16c82d503c2016c0a6845d132105360a686ff0dfa32a42258df8829b065c03586fb088e115464940dd8146053406e81db03521d640218185047d076e17281ed0ac903760a680a303521d640218097084a16644c2897901ba2d0c5e686690d02175c4bd40dd812e06a4051875912f20374021809703ba26120a6c0a303521d64021809703b626144bc814d03bb16f474c414d814606a43ac809703b625e40a681dd1199053604b81db014606a43ac897901bb06c406e81e51199037604b890d12c61b7c051875912f223dc57082250246203440887c5029a152c4ba8bb707860ba40218097130a028c2cc80dd096e42fa0edc0a303521d640d8804308f2005400780130566050c0c28b5d0aca23541e9806d03b6192449d8913027623a41c281d912d20ba436f83c3117218b44068569217e1c4c81d86511362084c4a3418581461d641598143036211e400981df03da07ac09d88db118a2384460818503b2232a0c2c0dd07a6236c17486df06ea0f0c1128185101a15a485f87132076194446c821311910ace15981e703da230a159c015001e004c47e81e311a907660df88368353010c04b847b002a26044ea83d303520ce40ec871b16b6105a0ecc0971302028c16682d10ac906a604b898103520acc166809716ca26020d4c95f012e26040d4838305c106a604b898112be0b440d481d90ce623ba170c9050567078c46e41d9814615944da80971302010c4ea83d303620d0c0ec81e1082e246c4828549037e25bc1e1812314a106fe23d8015037d06a605180971302010c4ea82d10aca0f4c23d80150fea1fdc0d488ef068607640f084171236241445c896f037f1bcc1c88b1504b906a602189d5084206a406e80df1236162c4d541a9812e26044af81b111ba078c3cb89048087025c051872f00862d745b681bf0e9a260415981a905a307b446e41a981461d3416681a9079a004c20d841d072629ca0d4c0a30e9a257c36c86bf08f611e400a801312de0f14166841b072e0e8c482813f035224b41a0865504c506a656c83710d4e0c9c168894d041e06a420e83d1123608943fc880c83530b9c184834311de44fc3fa882103521ffa168c32706e20b9c1e78b4f0caa271c1a1821111de44fc3fa87f70ffe08940d4c0df123626ac2c081a88567010c04b80a3037e1d344c0872f16da2d7423d801506720acc32a82c704c50b3617288dc858f0ce41e6838f08310ace19c80a30e9a11ec00a81b103be07ac0f3891b11de241406e82b312de0f341c782d1082d0ace36c8375044a048c0c288110aee1f144d5814d0a9613b44d0425588f611e418d83cd102506fe04b89830146010c3978b6d16ba09540df82b284ab09544e4804313a617dc49742b3812e260c05180430e5e2db41a082e10489095602180971306028c3978b6d16ba109421085ef037f237c18b830b05ca07b420e40438e5e028c0df82b3058e010c28182ed04a9010e05182b3058e140c4cf842112ba13dc28685111352264447689bd0652449c44a892b138a010c21884b4858f273c3a789b285672bdc4e08af7005a06fc39780a30e9e26bc28182550a22140c5a842558d8a11ec23c80130a221abc79c86f7079a411c06941bf812e039657b897a812f028c04b872f0ea22d2c57b89c0812f025c07289d301460f840df881f04aa17ec49b428b8b3208441078933169e250212ac9d30146207c2128421043608062fa8932837f025c07289d301460f842cc89d7164e24cc2fb893715f6237a072caf71382025e051875d037e03941008097037e039457b82550a1a2d3c4e184f707ba194458a90c30e921a0437985690a221b544c68915077a249c4dd88eb134e25ac196821101be10c417486f084ab2bdc4de4097837e039404b825505160acc57b89c28567430c2868af7131a26f432589270bf226ea145d12713862f3434086d484ab028c3ae8200812f06fc07280a30eba025c100caf7135d025e0df80e5084a108457b8503012e1ecc10d85111336252448a89bb12b623ac1dd86c104260b9c192904101ba391a04bc1bf04aa025c0728af70f660804493425581ca028c212842306be252c48c84f7077626a436189bd224e1aac49585111d1e0cb410782b511da25b40dc82e906d629fc3db4097837e039400a800f0026025c47a82b3036d025e0df80e50a1a025c145912711ae0b8c03482550ced0ace3148a84851714340078bc903ab108484d417d884a108459440e581461d6c1f089050b322d2c072896f0de62c540be893f00d223720bec47b002a453a072c0e501460f843ad86df06d6)) (q (ReplayFast.packedGroup 6 0x16344d289b901e2244c1e88401082a04841b1904d151225a409788fc853b0bcc52e829d12ce23ec1e6839310490a7642a914303ce24744b88907025e1002148c05d001e2bcc02d805f0a122342145c9bf0bee26ea12ac5690ada03bc492423f8092337a112c3a3044907be0f788dc844b11ec2368635083d088e23d800f08e6004c21082230d92196a0f7c05d03dd086e212842305da37fa02ec8db00ba237a077c423084203bc2754213866e1b3a0e0c337065e26020bac6a70d3e257a02ec06d0e960054007801304261cbc0e0805d02ea06c42e387870a0e13ec46a88d111a615b42a281e710ea16ba0bac05d05160704109872f00da11e42368015001e11cc00981750f0e2354112850709f6157446888d30b1a15142b68d7a82eb017414588c108421174020806d0e961df427a88dd11a61a7c56e405d84261094210821b005a1cbc23d800f08e6108446c88cf15e6017411f8175068e1994464863d01d105d646c872f0846003c2398421118a05d450488d3086215dc2298dee847f1b1411f41c180da1094210821b0efe070412a428d8d222c220e0c06d0f061dfc1a082130db21d2c2128421043600b41008015001e004c22e828b0082236446e88d511820cdc53e889b11463b143c980c504ae231446483d115fa234c2b68101215e06c40e088cb082a0e4c46142578c7a4152109c06d042601b421284210436095c470876b0ede089412a828b88420a2a112c015001e004c112428b80b2117212bc8e100da10843b5876f04ae117402c8041002a003c00988dd119a2354460833114fa228c13ec79301f5095e036876b084a108410d825591b2233c11fc5f511b9089646688d5038a2302109c77111c1081604b8423084203bc27585bb1805025e04b806d1305010e036804313ad080610088db08f6005416b4201840223740f7caf3001e07ba100c8df00da236c3668425084219ac2f5819a83df2bc402f41eb8ade26b20a0c3150281079e3a7830283c305b42e24037853e00da062c74f0189077624f852e83a7074c1cf41db868a10da0ecc5b511550226165808883671aa426c418b893e17a2046c9f5011901b637c806c82ab11bc4144141861a13a209ec4711415048e2468d9e81d3114c0f740e584d20812071c14b2351037621284210435025646f806d81c6028c072806d0aca025417280e8812b025405180e500da15945ae80e301ba11ec00a841b02460e541ec82608247028c072806d01d30054007801311ba1d6446a409581c6028c072806d16ba0f4c2b280dd00260b6c892871b14e63b2a036c1550a1e03a407180dd0086004c03681b308360254163839301a1025602180dd01c6062c03688f101d206cc1cb841b02ee44941c88141120e048c4b8406d831605dc0aa80e901c6037409e841b012a449403683910282230446581231185025606e80e301d2055409e809504ad04f654a800f084204f20c5c15501d2038c06e800f0842062c0ec8a95027a2e7c20d8095072615aa0ecc0e901c6010c48e81b307a20d4c07180dd08360764576418b81d2038c06e80430026062c48e83d103662b6420e81a50092076419c80d083b3010c07180dd083a0d04498830b01ca275423d846d0842449431b8e9d0bee272a0d9c2e511c1062e0aa80e901c603740078421152a04f40ec80950ad504f6172813c81d3055407180dd0086003c4e883d309ea062c35e89a903b60abc0ee895d058e411c4b68903173e0ba428788ed066e037c09189192186161431c80e900f6371c14e82df129624ac107828c824706cc09182bc83bb05540ee850f11d907760aa804313a213d44d481db0d8e0abc03e80e301ba0f4c0ee841904fa0d8c21280df0ce61fd442a8501133e216c2b4852d0d02077e2eb89bc83bb039434180e283b7038c02180e513a20f4c06e86830839062e071804301ca27441e980dd031610741858341084a108451885ef138d062e07288dd0316038c0dfc47b002a06a20c5c0e501c6062c16788dc83170394071804313a20f4c06e841d0842109432c89c7068228c20aac0e502aa062c4e641a985b209720c5c1551322062c2fd892a8317038c06e804313a20f4c04b89910352062c20c847b002a0b245a641a981c6010c4e883d301ba025c20e818b8bf62cca0aac0e501c6037402180a3084a10840aa8a95043627544a785f5139505560728155164e062c49689210bea24a20c5cb2714562c9c2fd85f9138d0256765830b08f6005458a86510de6443c130806d012905560728043014627544a785fb1261053649e892681cb039406e80e3068a010c4e884370d8a0f4c20c82af00fa09f454289bc827b016c22e40e581c60d140728af70086270a072c0e301ba195423d801507a63b2c5a6841881c7025c07280971302028c06e8043130a05544aa86a70b320cac3ac897901c63a644b18371027a053440f418583060af209ec4f50b9225dc29f850112ea0bdc86988430ff5038e04b80a313021d644bc815512aa0cac35382e7008626142b4857f0b0a25dc48680e3030a258c1b8813d103e06a442d818a8353025c4c0832b0f22215a0c5c50112e904f604b898105ce0cac0c2896301c61af4051818b10ba1f4c14585f50279062e071844909b50616071809713021af405185990086261421284230de63a3c1ec8b150c96250449983c70426) (ReplayFast.packedGroup 6 0x11ec23680dd0d521aac31b4189811203340c481b3012e1aa406e41b3819a01b43628425084606cc34d8a850d5227020c4c68101bb03341a58ebb0113022457b80cc8113108404480cd0fda1b1406e8a2503d6016c23d846d00d218da06ec0cd084a1b442eb80dd0ed626f206ec0cd0da611ec23981df043619c40c480dd0a76199210dc4210112426c02d800f05c63a320efc425019a1b440ef420580b611ec00a81ba83ef1864051847900fa06cc0fb8b831c462ea41f888f7028a2bb403541ed8d8a1aa421284230d361bb438684d3083507ae0f58bc7019907ae0448421213611b403c826505ea003c009811700c2034c11484c10416397421641e7917a01aa066c0cd0313022400784211d1a426a066c1890112108420680cd01120624210805b2136014c00980d503af1adc40e41d586360c4451241c3924625d415a8944837f0d047b6867883670c1c18882c4821b04344e841a983ce1e24051418981122c341464119823226e40f5891c82330464489856d122104662b985771349040e0ea808881b710942118290819b459410d40cb885a39ec30e40c980d20532062c6b10dcd0256016809481132644016808901b6031406480958ed6025404b40c981b602244c880c512e6262c4c9875f0662028c3b389950192040c53e88a5104e0464065890f20720dec06689568197036c4c5808912e6264406289930ebe028c3b389950192040c198842114fa04644518879113a210434f88bf00b611e42368015001e004c0eb80cb0ac606242a483810e0616cc2d78d670db61b742458d291131046600a800f0026070c06581888207264c4ca89730662262c3af89870a8a1a844518879020606f448782050a29040e4c58423084216bc2b490d68193147c4b9898b13261d7c0518767132a109421180c906f60dac4ab89650d763a3a064c98b132625cc3af80a30ece265434f88e70426229441381c50662109421183f70772259474786b7131903160168973131610944cb8757014603144c987870192040c28f86b3023228942eb898c8207262c4cb87570146016c23c8425002a108c00784730026040c4c380cb09e606242c68989038615b426b8b1d121e1c240eb8bbc82070cc41df8757002a003c00986a1098a226c4528189104e40f40de890f07ae160c4b240c99316265c062899306621d5c0168479084611cc21081a90366261c350889b10aa06fc064895706ca25941eb8593121e22840818988837f0d8c23c846d002a003c00981890abe0de41be836912ae24e44b286b50c561caa0d9c015001e004c06580cd03120de44ab41a9884a0054211800f0026147c35981190d361bb44b2836506d206a2062c75701461dd44ca80c506c60dec19f8956818b1d5c0518775132a031445d8827116a210436c8e39130e06fc81f81c5036506fe19781b38a16239a062d12f018a15a42b6890f01de26220d4c957019e0622044c0db00b6022407381a907a61da43248991005a1b9c35986a90a3d06a604480db1316265c4c8877b01461d4c0d9899281cf039c02d417d859e06a2073c2cf01cd02264ca806d01121dc44c840e7837e016a044c99500da036c044892102fa039c4c7417d82fa265403681ed132e262c4c4856d132a1b64036874b13261e1419a8b4f14fa250c44d83c9100505f64ca89970db201b43a5898b02fa263c0f689930f0a0cd45a78a7d1286226c1e48ec50e6e03142b480ef121d07b63bf805e82fb265403680e796021dfc4c84089932a265c36c806d0e96036c4c5822906822644016877f02fa264c34f808901ce226c7628257018a250c57e890e81cf1a8c109895711ce039c049408993261a7c036874b131215b404488b71d5e15c453e86a304260c044ab88e7213e03344c340898db201b43a5805b04ae07b486d8943121e18e404440db81b62642162c07d055e10720f6c3cb0aee44d206dc0db124207b44c9833505961d2c3c187790ede25cc4ca8997077e1a7c36788a5104e263416482c4859701b44ca82b3131907b6490805b005a109421186c50efa144427b806d11ce26244ca833301be1b0c35486e70d36265c36b86ed12ca0ba41e281ed12e60b2c16982dd128624e4107878d1c6d0b2e03689950d8a00b421284230d521a6c37689650cee18ac3868939056e0d9c44541ed80b611b417281ed08360e9c1d2807881b7036c4c9877d112601b44ca40db845205f436680db00da2654159869081b708a40be805b084610843a587830ef21dbc2dd8973132a265c198869f0db20efc367889b1d8a44bc39a82570c72250c044890f0aee262427c84ed09d6239c4c380db03723aa2164c2b3132a01b43c18973056a250c5a78a28858b0fd41bf837b1272255c3148b9a85671ac40f7429d98ca111c633429185da1ad434d425586ee24d2111c72b04c108061df83b912e107be21282fc83cf2e2c4bf419b875a153a02ec05d126105d60098a8c823f0c3c18d8414821b2d9c4d940958d521b9a02fc4250842088c2f5405b91b6016c21288d70d620bf202ec2550ae6242202dc05d118e236c02e8af3001e016c02f850f0a2602540868787164e066a086c05d001e2bcc02d805f09fa043408f811b0a26143c46f80950e96236c1008771012605d414881ef08f211cc2c683350d9e226c44e87f710820acc14e895903ce2582159c47908e6))) (q (q (ReplayFast.packedGroup 6 0x10c02e8095005a1b1404b808908421b4479c86f70efa11cc27d858d08ba017c02d81b102ba0306097809d034d024e0e9808880bf017403680890a2623aa02ec06d00b61084066845d00aa23ac021806d12f603340e98093008601cc04b8787164e01b402e81c5135d017602f80cd00da0174277899a80bb010c0e080cd08421174020805b00aa031403980970f0e032402e80c1114626943c98100819301b406440c180e6010c04b874b00ba0304451836306d60e043c9810120ae259c47d89110de62d22062c06d00e6270202fc0cd00b6108422e8055008601cc04b87870982017c020806d0e9603140ae827d11464504064c28b12590316066805b0842117402a806d11d5024e066805b0842117402a806d11d601cc03689c1019a1404036899b00da26fc06684f500da269c066842108ba1a940398043012e01043a58adc80db2bdc06684250bba1ae435b805b00261084583405d80e6010c04b874b0d3e084c367833111c9010e2128043018a010c06e806d01de1dfc066805b00ba033c0e980c880bb108406e806d01de1dfc066845d008613bc04981d30ee22bac07f811900ba024c23c80dd00da03bc3b884730efe0334021842100b613bc2c682e5084a17bc2f5831d0cce012450340ff812611e4039846d0ac603fc21080dd00da03bc3bf80cd012611e43b88473008613bc2c68df7026a382a07fc09301ba00540078013135e15240db40ef937a010c049808900b603fc0f1807301ba01b4077878507a6108408182d9074619e420a830b1d3a28ea081c47b08da109431a8e8481ff010c044850900e6004c4de86b701a205d4052847b084a0e743b040ef8a0e010a073c50701110376039804303ae2702062c6b70bb9024e02185030a02033202fc519233a03ba021c04300b6017c527805b08f600540be809301ba010c1e9800f00261084769841506160d040c4409388f6005400980e70212024c58b80d680bf01cc062805f01bb016c0f1801303d2034a062c05b08f611b417282d90c69017e02181db019a074c02181db00e6017c3b88b2700da24bc4e985f71391017e02181db07a601cc23d846d0c6218d42ef84250026108451d85ef0616105411280d6808701cc02d8043018a1e043c180cd15f6017c51d40c58112016c21080c500aa1172062c05b0026031403980dd00b6010c3c282e508f2108c23980130842035406980e706722a9420a8593063229ba06ec07300260354362847b08f20bb43578f390dee0e3c06e40e780263bda06ec013150103160f180d28147015c16f824a80e7016c00984210112031406e80e700e6028c417850708ba1ecc582407381ba031407380ff0352040c102807282070bbc376821081ff01cc23d80150336022411480dd00e6031402d847b08f2005423980ff0b260f5c0dd40ff8112037408682b30eea074c0628423001e004c21080ff020613ac18e86c900bb26bc145805c8207104c02d807301ba031408c81d102ae069a07fc089021a1dd458e808900b6015415980e700e603742118421023e1464275830d0112074c039810301fd047e02d80cf0ab61bb403481de821b074c0168a250c56189c18780ff9fa60532073c07300b60e9c073877b0365039e03983a700b6078c07382af0836047c0d081d503ca2892073c073074e016c0f1807d01ce106c08f8a250341036e62d8ca918da1c74624407381ba031402d847b002a01cc08681a902fa03740628073021a06a423d8015146603740628073021a06a459f80ff02ea1052039c073018a016c2398421005a036c354877504223aec337867706160b4c30840db81fe0374062805b08da036c051882f03d601e206dc02d00e603fc06e80c50112016c23c8425084611cc009877b02c21c2411480550826086c35a80db03de1bb409f80d309de163447f81a7023225ec58e836912d5058603980ff01ba031423c84731e120c6c18f86cb00b6108459881ad0232308409a8c0a80e711b4039862b00f10436044805b0026108422e850700aa034a039c0ff01ba0314039810d014607dc0f68b74821b1b1407f84790e2e1c643bb8a2500fa388c5c1816103ce279c035407381fe037406281a9021a028c38c81d503ca2894039811e83cb0c1c03e82af082903fe210808900b602a422e40dd802603fc08180dc83a72bec02d40dd8026037407fc0890a1e140406940dd81ba1de412a86b50ab20eac23d801504460bb423d846d144a18cc18780a481bb09542ac805b03ca0eac044850f018a11e40078473002610840518ea10b921ca4376850d09ea165c0e987c10c4e117457d804104ae3f4c18583230d922d4c4bd8201051a23bc4b789ab138e03fc17480df01b90a363aa89c284af24c44968755123d0956044850f0026140406a42298842117210dc08900b6004c02a80d0834306844de42118d8a1aa479c41eb874a43320efc62512c609544a941a1884a06820d9c2e51d7d040e034805a818b016c23d8015018a1d9c55d825d0c563a9a062c08900b62bec08181b3018a26f20d9c00f00261084189802d03131b2451d41038d521d9434340dd84223912044c05b011202a40814089819a016c044806d01ba010c04b81db05ca273a06ec0cd0d520374044800f0daa018408140dd811203340c480dd036618bc31589bc8367016c021809705b2076a06ec189019a) (ReplayFast.packedGroup 6 0x15603f804d0cce1214304842f0946057402a808f050619942e98794811f04d401384951c861eac3d38ee7107610d404780c784ca27a2047c4851dc601d431b80a91d7e1c9c0e386a9058217dc59b4055890a1824251813b0a6605740d08667005a04d414081ef15da18dc0a1871f0736015434d83e3085e3a542ea407f809a199c01684850c1204d43148ea31dc601d40a180a900fe172404782830ca6390c09d87ab0f4e3b9c41d84350f3e01ac75f81c7029a0b042fb80c70d8a1aac0998191a2ca0272063c6ad056e2cec5748b3c811f121431480750152199c03f85c91dc6050c751804d0c1204d43cf806b1d7e053410680c7002a1a4c35b8057011d05367088d791c2e167c56940c7818e0ac435640c79c861e9c41d84350bee2c3c589874f162101fe24286290c1206840ae879f022e338c7324055975a307c5dd8c2d08ea16ac1f8828300fd01363338651009a3a6413c83e2809b013424287410342194413c84850c123b8c31b83af07c5013624286510cce18a477180750152013474c83e2809b18243338191029a18a4328858700aa083428a851d009a031a02ac05100aa031c28c820d8d560052063c6b70bba031c23b41918322172204ec6950a7a1a142ee408d817a005a02ec135013a33fc02e900b013a023202ec09d00ba292409a8cd70f3e01ac66383eb046a3dec7ca409d813a104a0e3c06b0382071c6a641a9847608d463b405d826a017475981a919fd06f610681268353402c046405d826a017467f805d026a335c3cf826700d5017602e8048811b04d42178c4321360084372405d84ca10bc24281a90c12129c153808d0136442c0de805d21da00342e986850d0214f43e585890cc9089e2428bda844b149c1c541db8c16076a045c481099e3d7c04542238b8e159a085c11d0216227a10ec4831ff9086e0248d06806300c415642198e522a0a0f2c5d303c90786307822e81db03b40f042138c1e10e2108c04919b908361a68bbe840b3acc61f4201869a2ec20fbc5a9006d07be0b48aec83db1f6c105416789064454045c167049e3b6404541eb84d221120f4cee7222d079614b8bbf106e19720f1cfc302c606da0efc1632019076e29a813a83af0c7c18d81a51e190756241861302c1074e40b882a83a305c451341c18382113c1f7888a838b0c7c18d81a509b9041e2718106838712143068e6283830fac59141bd854e09720ddc14b06e506e60a5814718a106de0588f3a833f464442c873882fb019c0cf415d89460572017c4a302f9003e007802e836b003c50a41b3801e2402075c00f01d506b600788f88357003c10c41a9801e2eca0d0c00f1f95066e0078db48323003c2be4189801e39a20bec00f1e8105d600786e882c3003c816415d801e185a0a6c00f1db904ee007847e802f003c00b405d801e09dc51b8609094e2ecc1538bff07c645741ac81ff0ba61a6c332853300b904be7d3882a823f2e646c04119852e0052086c00f13bd04262e98664820719ac4ee410184e22b7a07fcdcf204d03ee229903281ef045c8c84037806e04d45028cc481e706ac37f85a7153503c65d2826081931a7478a40379d6600da062c26b046a032201bc037009202763cf809a806f00dc30c8048806f027479d80371ad6362433885f101ed027604e80c518c231bc632823511321794226887d109d03be30689ec81cf20dc5df40df84f6430206ec27f0c29033e29585b6818b139406240cd8036123c19e40c5818a3acc8808cc4818b11646a580c518ea35aa064c62304160dec16140c5818a352c0208247046601047528b1f08ba20cc5668acb0f1e199c31385ff1ade1d6456840c59ada43aa060c7051f2502be25188b2812f1a640de81b9036a28f204ac1710c2a14c404440938092336a044c00f017a04ec5c481ad04a62402039c27b016101b619d80a480bf003c1ee821c80bb003c40a88b10e8d016e019849f08b610f2021c2390f5d00567d8825c802709b44f9400f801e01b44de400f80ba039c02f800f00263d92007c07308f611e4021805d012a00b43628097011210843688f390dee1df423984fb0b1a11743a580c1001e016c4dc89b7134a03c4489400f80e6010c04b84250842017404a877d00be11e4044845d08e613ec2c6847b005a1b143688f390dee030400780150bd619ac2f7820d20b6046406280930e96268c49189751332070c4a286bf065a037c5ec83f880b701cc0218097084a108402e80950efa017c23c846d0aba022422e847309f6163423d802d0d8a1b4479c86f70182003c00a85eb0cd618e482d8119018a1b5c02080930e96016c399898513ae24c44a88545056a36c202dc8b70f6a03ea00ac9171392272c4ce81911361003e03980890842017427d8043012e1df404a847908da1174239858d08f600b436286d11e721bdc06081190026003c02f80f501e6031436b80410da6024c036874b002a178c02d863704a2089c19083b701f61ec476288550e6e268c4d689b92286247202dc05b084201cc044845d018a004c007805d09f6017c07a8043012e1df423c809508e6163423d802d0d8a1b4479c86f7018203cc08c80cd015e178c36980c90ce103362f180730086025c02e877d08f202542398089084213ec2c686d30d8a00b423d8d690bca3614064c2a10cc9030602d81d101810316039847b08f2)) (q (ReplayFast.packedGroup 6 0x37c40138f271c323ddc238846b1be2347c0978f94829b0534153c441037d05360a682b285330a9c797429183520a620e6c41f15b505360df814d039a012467d8b251ae206041488d7100d60fac20f8ab108c62cd2164c2a717a90736148806b0e0209ac20f90ab046a0b2c57f8b69174201a48dd8b2106f22a1a0a6c049059237b40e68cfb004e1e8c0a642c9809206fc1648cef039a08bc0c082b7059a01aa168c7a501090b36117826904ea41a469881a7028e05bc52542cb945e2b1451c42c9837e01240e682c904ea41a40d3825104d22a7a164c06b04d61c043118d8311050b161538e3485830b0412b41eb803608cc0f585d8858309042ba8b1a856f060439042a390c23d8a075c01101d506fe0df82a3140a024a15ac0130dc10ace11a8298839b02a40e642a3837e0a8c0248a051a190a8e07d81be8533107c1238ada807710141fe803a82e717040b941bf9b520a640248cfd1f0e327c2548e131b5235cc1518b1d04d60fac20f8235166a2bfc0df8ada85632c6c153c7ad023d0a667098e0b1b520a6458e826b0866220c71d8e791d4a327c20f82351f2a10b457f8def022e00540348f52854b107c5b442a39b520a667098291883e09a413a8afe851b126c7ff41238b5a05e415181228517115484b4133830245d47eb813284fb3cec054818880ff1e7c03f409d813a460c22142558a7e0952026c1470099093e293824e82eb0bbc0ba4249893a0922078c47d01e1050624e814084af019426340b985d602e2129c6bf0c0d06be007865e823f019417840a3836606ba02cc97d08360d040518059023d08be01b8d6482eb1bd425e869a81d712ec07584ea80eb01d40ba822f197a35ca128c08b1722331a121c09b0e82165a01dc49f031610ec01d407580ea375c6bc422f8b4a16746b841758b5a2e642d08d7a82ab090c2d191cc807700ec70383208263122c53490c4823f07c45d781f88233134406c410d94f22acc5ac8751165d0276365919681370f7c1ed866080eb0a6408f400f8f3e01d4007827901362764129818880eb003c04e810d00ea04c404e410d855e01f4086409d8f3e08bc3cf82af00fa121424f827f14ee05d47c68fa902aa094404e4075890a09e403a8119016104362428fa9093e0434304866904fe29dc8478a1b1f42179c3fe42558b52467a0aac4850c12128c09d815d0cd209fc847815484a719a40f2c1e515ad094613f80c6847306543a08590845f026c00781e2831312147718a1300e905560aa86331d5a4692063c1571dc5023e2d48c6a80db00642214055829238a2007c697045e0624526806b011e003c4858f9d00aa0514007822f0312242c805806d018e335a036cf9d001e08bc0c4890b011e043402a81a7149a05e40b88117196a294c0368fb280ab04340d38a4d00d6402c65f8d1d1a7a099c02a408f801e0624485822f1f3a331c15e900b149a04346a6806b1ae6069c1338183011d0626007901f031107062158fc71056000c0038e411c7e117a0c4c9d9001e18242428a19201608e4117849f00663e740c4819103ce116c75b818b0972393c29e81750c6e425403481c1083629c2127c14702f212642cf820d16f108e6117800f00663e748058d4d1e76276480f8609090a28646638d73034e06240c8808b00d6079c529826700d22a72117cf9d201628141178a4d021a093c11c81e988a6429c11a9193106607a458e424f8882332a117cf9d001e127c502822f203e1104682824b8b522c7a11cc4532326336a117d00b1982114c11a8e7f0bc6424a106c7cf0f9a1eec7208d58831312141408aed0c12286424f81911fba18dc0ba839b0a7a12e4221864d176100560198e30801f1e7c7ce8189001e09e48058d9d1f863594677806b04ce0054086911f1bde069c02ac181011d00560078d651b3a01ac1f5826704f237b400a841b1bea2bbc37f91651d5a2bd200ac279090a182433390a503861c4400a805522b106267ce800f006e28148758b1f090e08342d4818919e108a6185841484030a0c100421f90960682106c48b091e33ca0f7c11b20e1055630484a302aa04ea083c18f020d06862d384aa830b06ac122414f829221c20a6cd711fa2382a099c5a51469013624a80270099003e385800e8263445404d40c7949a01ac304848102c212a434b8279198e32fc0d38cfd143605ec13380c6811f023c7e1411982d63f0a063c1c7083609e454c408f84f23cec50d8ebf038e2a62045c181030901fe2e1808a80bb02f40a78efc80a7060c064400f801e1824242827f1f1a29dc3588118809f02b46cd400f80a6003c09a804f00a31cb463b404f801e014c0138135090a3ddc6a68f95105639047e886e31b52068468e404d82f20322007c2af026a10bc02e804d090a182403f827906de070c79d8fc3205e459435885dd22b20054393868b0b9a173c732800f02620a8400b86d3009e014410f407f890a18241408aed0c6640bc1cd87c8809b0abc09a842f009a017622e909b048e06a43cf806b04f2099c55a404d80a60abc224804c80ab0a944ec83ae80a7186402e404d809a01fc02a879f04f2023c09a806b0cce1214304842f1dc601d431b814301523afc0e385c9029a2ec43768727115a1a143548235157e015c4508052811f199c2428609004e12541418653011e04ec0ba80c7230d014e02b80530a2d) (ReplayFast.packedGroup 6 0x5540da828a82ab0334095818f02aa0b320c7c00f08aa0d7478d84c100b20e1a0aac19b019b033409581550092063c5028cd88113055c88c807108de02220c7d16b009228146604155825603340c7815508aa003c0da867a831b003c01c84a509c2110c2ed848503b609e43068e6504f2288c252800f007213842218f910319063e066812b036e1e7c6078485094a076c007813504f218345118e65001a07fc85490171b4503360c7812b17ae2f4c22a82770092336485480cc831f063c095827703af075c875418f825604d413b804903e608fc22a84e1031e123c108844f0b4e19ea108c48f049a05dc535418f8b7a138411c83a1009201f41088b8d22d243ac75285a708c220cc22785950e76093430d818f0df20c84777828e83e7012409a81f3047f281466a41f388aa1cfc11f84e1009201642de845502c6044c2578387108e130472080d90a3204443d981770b221db40f9423f8092084411f80ff197109de4f882318256078a0ebc48f0916024a0dac48d091636ea095c2710c2a04aa02fc6c700bd04ae759812a83431bec0d084610c3504ae396812b036a2e1c0eb84550856379c73c8ccb1096146a0ebcb8708aa10ac73c884b0762146c0818cd0825706d4396812b08823412095c455170e33242158e79109604ac0818d0a836b06d439690a908aa2e1c6be8cce836b1cb48548d0882c3123c2468d08827b13842cb40cf89060584307849f02d60d742dc8d35027a06d427380ce82db05b46ec40c38186075a0eccf5b10e1030e0af85310186120c24e84e10b6a296c5cb8f09203204f20ebc483093a138429581d703b208c409d8ec707be28b40d2831d0ba1098e0af8ffc846316d486c419d8942067429b8e810b2e0a0c322422d8296052415e4059891e016210fc1351931085e1028c630962314210ac60d189d054e0a98ac0840f081c1b68f7883df33dc0078cf4837f33340078cce835f148c5b841aba30a00347b8419784e62ec20c6c48504ee18340e186370e32018a0b9cf331d9e2c6a0b2c41f029a294c03489ea829b107c54e413195ce299c0348a02825f478c1428889045a0382096c701085a046c41984652361046e40c842c8153052c2cf80a8821f0f341e8907a820f08d48dd40a983022ae45ea409b8912424202cc48d19bd00b60548f3b00b204b40548f3b005901463808b02805b0164031810f0ce2046c054805100b2018c2e3811b015243dc309802d081e058c39281071e1610440ca82a11dfa39bc71981ae80a3171c0b1872508220142031c677001e19d202ccf9d013604bc02c80630422123c2548db3164a3684223842b1cf2087a097c059013602a487b84a90e96222c39486fd0549026e04d806300b22c9425480a90e9604d46fc90f7032e1ca437f8a38813701640318413140a09a422984a901521d2c09786fb054a026c394412f8bc21bf487b8ce6825312242238c8f22c5018e05490f70952018c70680590e9601ac37f84a90e5204a2031c0a921ee018a094c0a91471026e054816300e2046c1d483a501b203440b285011edd018e054805909521d2c03587290e0d0166031809b0b7a02a408d81630e4a01c40fc81950e3603440058f6f1f1243dc02c406380c6026a087c0a905ad018e2df80a9021e058c0fc840b023616fc05487250576103c743810702c6018c0ca846b08e23c2c0fc841100e23bbc7378217042a098c5d18fb920961e743c2411987ce08c415c40a385f6046204dcf9d004901362248398804b06fc097844f004a028c6d5809b1aa6013463e813500b63682051c09b1aa636cc6d58211009a31f409a8da1014612c469140a3996a045c0ab80bd035637aa04dc09b1b5608440a684a918fa46dc0988d22813736cc04d8c7d154e36aa04dc21100f602a42e3811b02c61c9420881ef00a307e420180a2809b36ac2d182d5042100960df812f089e01440128441009a369c02482cd00b7116c2e0817102e6045c0c6833f1f650136220804919ae36746a681811d261e944168f951b3900960df812f00a2013475c8d4d0092335c24c8bcb179e148c012806b054e13540948dad00b6026c63b412999ae047c3d687c302510a9e0c084990af221b443987bb0f5a04a65728128804b12642cf85231522009442f860316e10136153804c804b06042918a910296217c4348e41107a2dc43eb8fd1004602142bd86050396009482a83c907d10136028812f037e35346ce804919ae060403284910b3e148c74987a50f523d346aa886f152215ec035866320d2013468e4051837e04bc227844100a1018e0548163021e018a04dcf430036187c7208f9f0251014604d804900a2335a04dc0490152026c16bc16903dd026e5928d9d0152112466b80650952369c29180270bfa36b408d85c71eee058c392846b08e2104404d80a380ba3bf400880a285ab06043b9416582260592166c0b11ce904be153812e84a3022c040414d899e414a097c1bf025e053412842cb883e294a065c60301950946024841f012a069c1288ab08523475c216414d852212a4097c14d025e086c5028e0c825f06fc75c81bf0092053467f812f05961cb465042cb8092107c67f8d750302045c165819702de41a469f81a7028e294a165c1810b3e052c87a824f0f9e34fc7a682b39fee4642097c14d025e3284024872d19fd04be0248cff164a)))) (q (q (q (ReplayFast.packedGroup 6 0x6fe00e8df28373007464841b7803a37b20dac01d1b3906ae00e8df48343007464e419d803a32920cdc01d18cd064600e8c76831b00746804161803a331a0afc01d19f9057600e8cfa82a700745c94135803a33ba095c01d188504a600e8cfe821b007468140ff803a335a015cd210c82124c2f286030c7e0f24793802700560a2201bc01d005a353200ec01d01fe1a5c01b40ffa152281401b800f0c320074805802d037e03fc1258d0881ff42a450280370c320074805802d001e337c09a81ef037e293480f81e8802f09847c0801681f7278c54b40e9a03e03a201bc037003a104c09a8a0519ea407c2208d0c819f02ac2a0409b857a14a41584093890614c406740378136110401b841308a6043407f80fb2066024a07dc45317f203ea086c03708a603ec502911503d2024a07dc01d005a40cc6a84037821a122c22980fb003a02ac8bd801d0b46005401b410d803a02ac086854116390436229801d0156104c73a84cb01ff454468240fb83be007206fc1df0059026e00e80fb221a012480f80df08a640cc04d801d005a07dc8bd4057956e015c57c40fb803a407c07d8b87006e07dc229842b1cf2212c8a6842b1cf2212c41985951d6606848ca812919f2040c67b40fb803a407c759910d01bf114c09a915119e1033e0af8562819b3dc44fc8bbe8103101c137815280db3904160405984d209d455b405182d209d48f48078805f027c6c8401d940a014400e802f055e012407d8c4880a3016402880df005e0164028813500da12fc620406da15200bc02c805100da4424622802f00b242a4028806d221205741258c3a80db12fc625402f805e2dcc01789fd005e0abc00e8081101242a473a82af009201b46834081805e27f400e802f055e012422a80810cae3432040c01d005e0abc85480810436012409a81ef1a1e127c5ce8b770a5616e4067848302d6084c09d4081855e0124036cd0f026a07bc0368aa71a1901b624f845509c208cc453806d17e1007e2948eda803b003c00e80810f3e014415781e30f3e276400f801d001e27c46378051019a44cc0f440cd80a20abc0c680cc803f1c2c3cf80ff003e03fc08682af019b128413c81ad13b20644066410d81fe292408682af036d043607f8a21088a1234813849d0072138422185e3055e213c448819d031903fe3cf8050803b1c2c00e802f14921e7c01b8135001e03fc6fd81f7001e04d46e683eb04ce3c4a07fc48d051503ce3068b6e803b1c2c079801d005e0994157818881e71e7c00e802f001e42a407982671bbd03ce854801d005e003c4f8826704963582066c4850942003c306818d035a033431b401d803a08c200fc2af03c500763cf90a900721284017800f13e200746ef8d7f003e47b48d0401f87d611542578ef9109d0076125800f005e42a44f8801d091612847728d84803b08f422a84af070e3c44424884f1096130414187bb1dce3b4474082c31ee6221c0bb83bb0002007c00e80f5065e03cc87490e7232234b2079cbc517863a5a066c6eb00721284078853d09723f92040d0a9043d014602c8a4702ba01640178051010204d4649812b2212023c643800f195206ac0cd406d8bc601b2040c05102ba01640408eb3011d0206017805902ba033404040db84da2992066c10304aa2c7a040c05102ba01647598081011f02f40ab8ffd08de374c5c48896810300bc02c815d00a2023c7598081191a312c247814b1baa05dc0664081805e01640ae805104e2023c2d48dd502ae05dc03c846b08e202040a580da810309c42468135040a320c877884709c239040428081050600647f2825c81b737540bb848d019b114c2d48bef1092214441687d7039203d48c884c10851023e7598c3b091e019463789d918da114c257842710910146017815d00b2014475980f308a6058406d80cd011e316407f87010aa239b442690c7188d03fe6318c510e3a0812079c2711d6605842428d9b01de07fc22980f3019b31a462b8ca7019a211c8af40f38c1a003c0478c5901e621247a685510df2085431b866d05ca17748b285c90e86075c355810c81e7023c8108c9709590146017815d00b203cc2298eb301b609c407f8729036a107c028819b190d014610b826d00a106d60b081db04aa075c37d83b1042e21247a68aab044a154462e8467084d03fe759810301fd05860918c8718d2051462b4123845a06e463140ff81fe058487540ff83e6123481380ff109230e4032842681e701641388eb302ba00bc00784851b3604d4077800d03fa07fc4fd814301e606d480b829d190631043e88c990246314a0dac4850cda34cc89e821481e712144fd81430c1a003c75981b501e503be7d282d301dd03ce09a81db03ae078407981f39896317438e8c6e81e703cc10b41e18a42149c09d849d18a5076e6438c6918ae32ac6228cad02470fbc09141d798e2313438e8c5e836b1214138866d1a66085407786b11f61066e0818cad0dfa05520aecb8700b1055613685e0825742a465540cd994e38a462240c380260a4202cc059009200bc5028c3c80b300bc00790a918fd00be095815503ae04ac0aa80cd0a560164241802f0092030a02cc0cd0a5601f42dc805909463c24241835d02ba078409d4059819a04ac0aa804908aa01641c384c106b9063e3388024818701f406181352152368a0aac12b001e) (ReplayFast.packedGroup 6 0x112411a81c080e301ac0da828b08920ad202bc117203e443403d816f0146015c16c8213045e086c224823504d2406c2f090a11cfe07ec37c86fb05ea178c0578275042e03441da85d502ea3b5a02bc16f01d6040413a807100ae076c0a3831e80af112402b410180f607a419c81b702f209d454e901b03f602ba075c1d7036a039e0e98f94819b107c06680d790120d02066c537017a055c09f910d022e3eec0689069064a01ac395833f01ae018c0668289053a052c54340d78b761cec3c340cd80d6071c1988b38815f155c0d981a4814b1c5433e8ed680871cb4021408781ae3c0c18e80a51515010e03a84a301d6010c06682c080874434080819b0342077c021866b033a0d84433885f0b2a38fc1938c2508c2000404340438202066c88681a103be05e4157807d00f604240dc8043015e09c4073404389c20e840cd910d0342077c0a382ef02de09ec03c846f08e2090c7ef80a3150e295474f8ec70085042624a80270892021c30f41018946033680f80ab0a82184c14b8271019903ae03a810103360b046ea81990a6e055c5c480bd221a0abc03e80eb02020bbc0d081b909c20e847ef832123223dd4260806b029604b2075c157221a0614075866b02120404834814c821310bc6ea84a30b0a184c14b81091ee103ae8868157030a10bc075900d213611740b285ab1681061680681a081d703ac6ea416582060672043c1791c8238fc04390fd05060d3413883e2829b01ac0a5819d0b561bec10c40eb8b0a02ba03ac72d001e01d2044ca9d158a2a8203ac0eb00f601d40a6819b058208fc10780b10322060415b808900d6069c0ef816f028e276a0a6c63900f6061415c81a7029a0a9414e820505220a2424c824f0a52051c2cf806b1c520834606816f10be072c1a182ab23720d5419783e5054200943be876f0986295c52c85ed0d9d053603d8185034e0ae40b2803704960af4109814d00d6079c2198e2910fd053601b827504d205320b2c07b030a069c15c81bd03de087c1268147043a0594035421d82de0b2a0dec185037a01ac0f3821d056e2a4434681d6843b079c035807b034e0ae4145816584d605920dec07b030a069c15c811702de06f42cf841f1562294c5218aad06a62aa20dec07b034e0ae413a83390299061607b84c1030a0a9414e8291051206042cf906900d6052c15190f4830b03dc2608185042641a40358701018506160ab8117017a034417a8185043e0934834806b07d609ac0a58701071a10ca0c2c0f70982055c08b80bd01a241a403581bd196a0cec0c241bd837a052c15b9005004e06d20dec1b7063211247cb87a480eb01ec03a819b058208fc0d081810b3e07440d381df028e06f4035816f055617240f2c66b14a906f60a385231522217c71f82710379074603d808f8272023a03ac07b015600542a0808900d60ae40d381d10cd6172403a8729155e0cc418d828883a301ec05580890a8209c40f240eb899e0d2c73a8171043a202408b8fcd03a2116c03180eb0b8215843ba851883a3133c0b8811701b2185473a81d114f615842e08ea6869701ec04a81a70572107c55843478bce107c2ea43459fc6001c80d434383021f821a0c41f003a091c4fb433d8006082219cc26905150ae60ac82b8866f02ac0d04335896620aa199c06b05161c04123801d14c22b1452f43318dfa1c0412a432d9f0e087a195c02d03210ca6016823e864f1bec30d4325817a043c0ab8a8e833f2b0c0cf43239f0e068218fc26914c5015e134823500ad0c7606b8f031fa50c6e37f82a084bb1e9472c403184ba39941ea8031011909be41f806c841f02c473a81a0835338d40d48b1a82b305e4107413982b2283c13780bd20c2223c1ad815906ae11f429c829302724524130831f14890c660db8b5704990c5e6a381da862b3f640884313a0d201aa093ce3f21f2049a188c17d0f4a2fca101c42d04da080a139c52704ad01b624d806c81df09cc077430984d2041a128c49904a104b6136812c8233099c08c41fd83fa3efa079c48501e50c1e24c805284af126c12b42438946090a040c08100d50c1624d80650c060c12100cef11a89049e7208e3f010e08040934305a25210b2181c1771a5e022a15cc08b049508a61f58267057104c688783cf045103ee1b181b102f2051407d870f0261083e0c081ee81c309ac07091ab1e6106a60bc81da82830dc4898404382820c82015c2851c6a400c32040298bca124c3018d21005619047938e7f0c7e1f941e4820f0052010a00ec01d0351071e00e81c685fb00748c741e7803a079a17dc01d17550bde00e8ba685e700745bd42f1803a3862177c01d16fd0bb600e8bac85d7007460f406b803a01aa173c01d18390b9600e8c1885c7007460042e1803a35da16fc01d184d0b7600e8bb485b700745dc42d9803a2eea16bc01d17290b5600e85b08583007465042a7803a37c2152c01d1c250a8600e8e1a853b00746ba4291803a36aa147c01d1b590a2e00e8da6851300747064277803a306a12ac01d1c21093600e8e0a849700746b9423f803a327a11cc01d1c2908c600e8ca2845b0074707421f803a36a210dc01d1a99085e00e8d78842700746b84211803a32fa102c01d1a7d07de00e8d4083e700745d441ef803a34f20f4c01d1a75078600e8d4283bf007462a41db803a34c20ebc01d1a39)) (q (ReplayFast.packedGroup 6 0x8ba02ed1dd0f3e015402181ef01ce202415e901f1e9606a2029c0550086126c032805d0f5a014c04382050c063c72043c01300a615a4021805500ba1ea4437849b030604040c7405380860154029805d850a3cbc58d8fbd03be00b4045405380a60ba41a6805500861e7c03580a90a4615a4142849b002601ec3d287ab0f523d343dd8ee710de021c0c18149029e0d3c08080b3016e02d452481a71e7609e40588bb10442045c88782ad04ce04640828a9907ba28fc07e836b15461ec42a984c304a5014e02a80430f3e01ac0548523050a14fc02e8053010f292415e405d8ad2000400d805d005a079c07540558086126c02a879f20d20a440eb860302fa02fc3d2821b0656039c862821e80ab010c24d807b00d6021c148803113b209e47e1821f05fa075c0c4814302c6022c02a8037041a1f6442f859f03960d541b5837b06fe0cf40294087810e010c03d86030e0203040eb80c3016203dc26082028187010c7438113043e3bcc29184c106090306021860301820cac073801b1e0a087a060c0c10085021e021849b00ca3cec1488603010e055c0b181d70183086c05fc5270c06126c188811f00021f0c61240879e760a448ee806b0e02080c0b284c110fe2004293854303ae02f404340a3952206bc42f408980620a92036c02d0086478c43f8e41107e095c0368f2f1c6a2c6c1208521065206e40bb872f0211010e009804305e202244ec81f68087004c0218239011207dc03d80bf05c2028c047828e817f004c04481f720d201ac3808b87171e030a051c013011207dc15b83128113004c02182390306126405f82f101122e1c009816302260a3c7b580a28113004c05f80430472060c090807b05c2069c0a38089043a01aa044c07b034e004c17082f1047214fc1b182b70e0209b41478271011102fe009804304721e7c0358a4905c2093c147900b0181010e0098031008607dc05f826904da0a3c0358541015603063968230817f004c07382e1028e02fc13a816f0b36298a05fc01301ce0b8402181f7006201ac38080bf11061e9c3de816508c22b9205fc0131cf210ac7f680e90461010e00980e705c200c4834806b0e02052c02184c10259010e05e8157010d00c60188043203e02ba021c031054e00c40098caf05e100c6021803113b2006c02080e70f3e183413c849b090a004c29f807b03ce062479d81fd01de00340ff9017017e097c1a68317019205e403a40bf8c1a09e403d804101ce1e7c0c481fd090a3cec077800d002607fc80b80bf003601ac1b7849b05060b3c1698083038608543d387a90d6220ec794807501c636e406040e38b7613c45f040c183b606ac0bc80e28063039c021879f0c1a09e424d801300f6276405f814d201603040188c7b01e71a0434785dd01e50306073849b0f3e01ec05f814d0182045c671900b00c6070a060c1ff022e02fc1b785bb038a338c06080f2829b14fc03d8f3b03ce01ac13c836f090a0bbc0cd81df0312149c0bc80ef041a038c0ff819d0cda34cc10a86b117c1010e3cf801301ce0b840a682310c1a09e4242807b00d6052c063818903ee3cec0fe852702f203bc00681ff202e06fc24a8127008505363cf8013203e06fc013849501ce0b84805828f04f201ac13380c7068a07da08ac17902fa0b42082c17d0579011e225801b09361e6c3d28839008e008c721817f20ee03e4143811481cf29240aa80e7170e0a44301802d0322126c0328e87029a075a03bc07703ea07e4238819503fa04120b2c26d0c41055600980e7170e0a3a073c72d02aa1cfc157802d002615a403d823101ce126c0b2817d0c06078c160416580260abc0168231050a126c0aa84e1093a16f43d2888d1cb22c6c00c8177088643cc2c84155855e00b4009872d0372009c11880651d0e058c0ef852704ba35547e182c0829b149c7f68468827f006c1428642827b0f64084c49d0279041e793828e8203148c7fd40eba10e0af2073c1df203e07ba06bc01305e23cbc14282c11b8a390c152901f054d03361498bfc814700b4118408d8502089a03acd47045d01c68f183eb2359014e24c814900a50166111802c80a309ac161403f80ca12645ee8f1c8027004c01f807100a201ac8868163005a3a1c007841f048e007403a8a5f02921cb40ef4051805a003c057910d02c600b42de800f003a107c1238ad514be01d42a38051003610b441a87a11631014602c8190807f004c0388163005a003c03d803f00a2059c057802d0226023403580a31f0e01ac00781d702920cca051c23f0322077c0518149016607642194051805a003c02880af8e5a0b02028c07b007e059c089808d015e0cb4057801b04ea184c0b18499019a0044059805104c20a0c1a68083115e1e947a381d6819b034c2608f8703ae0cd421640af85fa09d43098163005a028c00880b300a20984141834d00b9028e0c8826901a6034426082f5085a20cc3ef801d04150236016807586460a2a02ec23f03be060c7e7403fa0d2044c8c884c902c602f47dd82bb005a003c03d805d061a0c3c1858fad0d3607fc0468347007d01c65c3801280af0fac380830880871e645714013801e01d402180d7019a407c0098205054e039c14e4013a03e107c066910d00ae01ac0388013042608bc380844902a9004e00981e700d60fac0518701020d028e0f481b702f2) (ReplayFast.packedGroup 6 0x180c035826d1dd60024008824d0086068480f8295036d006e00d807d00220024145824d05d6084c13d85bd015a05a4203807680370044004801b049a407c65781b6803741a400481e9001206840bc828d0f4a20b4216842b0f721304222807d02de0044004828b049a0bac04081b71ffa21ac238800b007a03347ef80d280230044157801f0082004c004807b003608b473a84cf016244ac0b3401b803e00440218603027e1cc4157856900b1004602180130012006c116828b0c06009c0f480292322130401b801121f6095403586fd040500de004802703d215a40e840298012009c0f4856900f6044c04740278086004c004822d0c061c8c00f401b803e006c0218013099e44ac523828f00ba075a00fc01f0086004c0048027045a0b9c17281a105160cdc00a81b7089200a2013c01f093215a4021801300ca01ec0b88e7500d2025402980ab006e0a3c0eb86030a522014782886d004e28340da805b089d014e2418ffd0321007e1578013001201ec02981a1041e08c426781132322007a029c2af001200b402981810606084a029c08700a6056c0414053810e01540b8911500a501560218013001208b402a81e880a701ec2b482af005a069c0218619002601ac02981f7028a19c452a408780860abc01680130012084c1709115236e026a042c11f0085020e0048013045a014c18940818086004c004822d02e609c4145405380860fac029406d89821be4101406989522df40c8401f855e00b424c804300ca007c0ef4059802618640c7401182a2016402180130012284411681a10c063bac008802280bb180c78240558a520b22029c26b008629b413787e88087014c3cf870b001201a40db805d0f4a1eec02a80430c1a09fc0fe806b0012402c0d08213090a004c03d8a171b36079c0f480ef001a07fc80b824d0266463412a834d0cda34cc3e4821480d300243858043201606840098d4704590176004870b00aa084c021900b0342004c116849b00f63ffc50b81e88087002438580550426004c116828b00ba06840348bd51c6a010a034c70b00120a2c009822d050a015410987ab1dce4484023405d80260024385822d050a015410982331e5e1eac773879f045201aa02ac04f04f201ec13e405380260bc4029827104ea0a440358285015e00b414e80d70f563b9c89040538012185414440478f3e01aa021c24d203e06da01fc2010aa900c629a86ef0275008e17c8e7b1d49004613686f9010100260298b8700a60024008806b02de09ec2a08079015611bc238802320d20abc03e8043093600c430180bf03be0bb417b82fb007e07bc0fe80cd1fbe01142608305085a1494419882b105a165472080471a8a04440ed87f303c1011606980d901760aa2018c04309360b0410280310036051c1528fe31fb6401405987628047014c008806b0a8202ac396819a80230024021849b00ca00440a5829d0c061c0410185430089004600480530086126c29f806500220a743808023057a149c3018045900e0592011c29d06c602f40ab804480230044011870106c60024029853f04e209b45328ac514c501161388fad033e036a011c0110012014c011900d0581008e0048031054a167c0c080110086126c8ba83150f4a03d47a682b300620a940c0859f22ea1ea479481cb0036014c021849b00f608140d380c906ce09c4525401182ae0024029853f0022008c10282710e0208141b1826d14022b144ff40238012014c021849b00f6149c05f8179041a00c413882a5034e167c71489e10396217c02a401182ae00240298043015600440ef80bf058100460ab80090086126c00d8011040a00c42938179051a0a9410680c90f4a167c7a68a1c8023006c03481570086126c3018701014602fc0f7801102ca21fc720811102ee0c5c72080830506004c032849d09c21e2c4008be303f614842dd813d04b500460ab8043003602fc17d87010c06126c032816510fe220c72088011da2020c0bf80230a4a0a1c05c80f9046e0112004c053090a402c6cd879f00d609fc06389fb028618340fe80ef002207ec0ff80090c32010c24d805d0e5a077c0a680310a4e05e41068127099208fc3ec859f039203d47f780d480bb014c242900b1b361e7c035827f018e27ec0a1860d03fa03bc00881fb03fe002430c80310086126c17e82b900ba3904093811103bd0176021849b0fb201740f7823f003603241b68de080bb217c3e6859f039601561bf835480131864157807d0086126c032807b05b60b7416c819b057a00c400d824b0572069c12883071c5222143d287a9069a0d3c3ec80b510de065c08082d305260b3c10b8fab042a3f7c35887050d36132406a800905ea08dc11582090ffe0d9c3d880fd1481014e0218055050a126c029805d00da37540bb80850f4a3b348f1831280db01740298055008641a403591e300da04bc43f826f04950176029805d005a0154021906913b207ac160405d80a600c402a804320d2276403582a501520a72029c05500860174035805323c601b4097887f04e60af2029c03100ba01ac029804300aa0a14009807b054a07bc13c8fc302c60ae40d3824b07d6099c54c813101f50176029879f011205bc13a807908de014c02e80550086149c162849b0c060a1408a8053053205f4158888d04821cbc04380e70651021e0bb82b90212))) (q (q (ReplayFast.packedGroup 6 0x3400b826900aa08cc0058039000600dc7c180290a9900360058b870071002e00590690002003c0138055007a0d847f6886280171d2c000800f0a7e1ca400580070002003c3a5853f0e5206c401380170162106c440400b80d60fbc0a585ab0362000400780270df61d2c29f800b007a02f40ab8a8314ea172429b810f1fe6434416380d08017052c000800f004e0894433881b04e2184c14b825f069a09b41c44001800200ea002c055000a027c026819a800b39d40094003801600140018027001a01ac06f802b170e00660298016801b001406f802b02d23df400b80010076128c11e8f6111e621ec00c91e50059002e00280110046075401d4005806600741f68193094a00fc1ec85bd013e00bc01a9181000a002c006805f00621bbc130811d00de07c201fc5bd032619fc7e2401d803a00ce79583ed05e60dbc86f8f1b0065007600e803f032616fc27984dd094a011200ec0a7007e13842df874b1e56064c0d88569008e0074123845d21362b3c5498ac9158e0b5443b88751d5e1f1c35082ff0602010a023c03f032616fc26e84a509fe011201fc1930b7e1374252803f008b027c870403f832616fc2c8873d094a1374085403393de0b7c0f9827705c611445bb40058e8a068c0024009808e000c0258041003500161ee809880070004007803a8003001401382790002001c0028189004d00060028027009e008c0038005004e285c01e879f00d600e4004802b08ae08ec7528fc117e220cc415800300021f7c71f820680470014013801101ba0044002802700fe007e00382cc800b001400b8a470022008c03590fb04f605bc03c8471007200cc0248139019a07f401e8fdf028e149c02284c1085a00fc08d882b004a1be471f801f08120ecc01b834d0b76025c78a4023800a005c003802b148e008c0084005800a016403591e3110638ec02b8039000e00ac11982690196058c0898f5280b3015c01c8007005608cc134816901963ccc014c883022638ec7a9400580ae00e4003802b04660044241816b0b8600a403582690c06032c07284c1000a05b402c402980ae00e400885c302d6120c003802b046609a430180cb01ca00a4260800500b3404c01b4057855e001c0d880b100ae39d40084057800e00ac15781b1016208cc134807123ba01aa02ac0070055014e5e88ea480a3012c035804d000e0234209404d80260134025c051099e0054015836302e2185473a91b7221a099405081df047e06441f5804b002a064400e82c280a3005400940238e02008a025c14502f614a43f587ef0f763ca40928fe90095013688a806a801300240dd404980120b5a021c009030d00f60048210807700240c640398012058201bc00902bd00ce0048152805b002409a402b801204aa013c00902510096004810c802f002407f4015800e1a5c20940078012005407f8235002e04a40168161000e01ac1f5826b2376014401287eb070607b2012c009002a03fc0168161002e04a4003806b046a0fac13591bb00ae014437c86fd02ba1fac08685c11d9a1eec3ed80930c3a3944105821108ca0502003c007002e107a003c009002e04a400a80ff005a0584012844508b604d41348f950f7e474c415800703f611943008e3f222a41a413a826102ba08441a691e0804b002400b8129002a03fc012901f026a11241348026804b002400b8129002a03fc1348025026a1124013c27515f100960048017002a00ac3a58025004e063416b81530066127c75b818b03ba10fc26f864b0c8e1934384803b006e0914726834906761e1c2768275236900de019806120ba13e43c3402b8012057c00a802d02c2043403185a516aa44542e440278012005c00a80ff005a058431c8671168e112409a803310d6057c0c787310e960fc45b587131669005e004800f031a005407f802d02c21e7c03583eb04f218347e1814313b208440b8815d0a4e099c004801501fe08d402682c3026a1fac01987bb0fb63c3c00b401f801238fc8c6834d177e02440c64015801200548058129019e01ac4f284cb02b9005600480ab002a112409a401b80363acc024800f0026007c0da8021020d007e024823308ae3f04133804680373acc02482790092006c250801f04b21e7c4ec80f10359007e00d800f053e00e4306826103fe405c0e784a113b206b400f86eb01e5007e25080390a7a1a142ed809c803712843068e810f3e06b413c813704bd004e004812b082600240078231003608fc0958eb3003e004c0dc401f801204ac25284e10072288422184450bc6007473f401b801204ac0d08eb3032200240078231092e148c09589f10f3e27640cd806b03be048c2cf83eb00ce05ec13381cb0f9e1f543e688051dce20f45e0863b057d004e026819080230574004c011003e006c0218013001208b43f881a08023007c00d80110086004c004824d045a407c01581b6803f443400880130472006c142801f055e00440218329049644540708b1c803f0044009823900361fc4021401b8036007c008821e8037006c267801b09061f7400f801b0906009c24d8011006e170c125823f0b9604441318158806f007c013801b00223e1401b8521047e07bc01e80ad04960a343d68084807b39d400d40378036120c88d4029890605ac1ae806d1a69009e00880130472007e886801b80260024116801b0086) (ReplayFast.packedGroup 3 0x2c000800f00aa005c11e82751d4a115c43d88330bc61e3c2ff86cd002e009c0038247083e09a468b400380160034237906100160034238846f02de00e40018025000200f40a38013006e069c0bd81e5000e02c44ed401380aa000c01280010e760924052802d053600847b08016801b05bc0038a1f00e601e2005c00d0072058c005400d80aa002c0a18001001e009c03587010006009400680550002003c013801900d5002e000800f004e01ac02a801900aa01ac00580390296000400780270e02000c012800d9d4a20c47368355020600da005c001001e009c03580551efa0062001c00b0072058c000800f004e)) (q (ReplayFast.packedGroup 2 0x2e00a80050006003c170842f00e9000600d8000800f22a4000400388260006000800d001e000c02a8017047a018c0e68007048d000e00180110016007c006c003148e0042005c0030022120c076800f004e000c008848300d6002c2ca8ee70fbe33940628016801701544198ea48007002c00181691efa) (ReplayFast.packedGroup 1 0x1870b0012000c5248001000a0144003822e800301040004009801a002c001870b0012000a006ca490005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28674 : (runProg 6 (evenMask 217) (s28674,get4 s28674 0) p28674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h18 h34 h38 h52 h56 h70 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s28674 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z894 18),(R Z4811 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1641,(R Z6570 u104 104),Z1641,Z1641⟩,⟨Z2700,Z7789,Z2700,Z2700⟩⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u70 Z1141 70),Z5175,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1939 101),Z6828,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z590 u44 44),(R Z4173 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1365 27),(R Z5496 u50 50),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2260 108),(R Z7150 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3178⟩,⟨⟨Z733,Z4544,Z733,Z733⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨Z2415,Z7478,Z2415,Z2415⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),(R (R Z4862 u8 8) u50 50),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6612 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7835,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨(R u70 Z382 70),Z3861,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u85 Z1187 85),Z5220,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1997 101),(R Z6860 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨(R u91 Z1393 91),(R (R Z5639 u50 50) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z7338,Z2276,Z2276⟩,Z3203⟩,⟨⟨Z768,Z4612,Z768,Z768⟩,⟨Z1539,Z6166,Z1539,Z1539⟩,⟨Z2443,Z7657,Z2443,Z2443⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨Z1815,Z6739,Z1815,Z1815⟩,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z443 65),(R Z3976 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5367 u50 50),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2117,Z7070,Z2117,Z2117⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4380,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5770 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2335,(R Z7375 u104 104),Z2335,Z2335⟩,Z3257⟩,⟨⟨Z790,(R Z4688 u50 50),Z790,Z790⟩,⟨(R u27 Z1564 27),Z6340,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),Z7686,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3447⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3743,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5086,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6781,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2856⟩,⟨⟨(R u27 Z524 27),(R Z4048 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1245,(R Z5412 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2201 108),Z7117,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨Z1496,(R Z5854 u50 50),Z1496,Z1496⟩,⟨Z2378,Z7442,Z2378,Z2378⟩,(R Z3288 u56 56)⟩,⟨⟨Z815,(R Z4769 u8 8),Z815,Z815⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z7722,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3589,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R (R u18 (R Z908 u2 2) 18) u50 50),(R Z4827 u8 8),(R (R u18 (R Z908 u2 2) 18) u50 50),(R (R u18 (R Z908 u2 2) 18) u50 50)⟩,⟨Z1647,Z6582,Z1647,Z1647⟩,⟨(R u101 Z2729 101),Z7796,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,⟨(R Z1169 u21 21),(R Z5180 u50 50),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1959 37),Z6834,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4192,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1379 91),Z5508,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),Z7161,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3188⟩,⟨⟨Z752,Z4560,Z752,Z752⟩,⟨Z1524,Z6110,Z1524,Z1524⟩,⟨Z2424,Z7486,Z2424,Z2424⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R (R Z4883 u8 8) u50 50),Z989,Z989⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R Z6624 u104 104),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,Z2792⟩,⟨⟨(R u70 Z390 70),Z3868,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1193,(R Z5262 u50 50),Z1193,Z1193⟩,⟨Z2016,Z6871,Z2016,Z2016⟩,(R u121 Z2973 121)⟩,⟨⟨Z643,Z4296,Z643,Z643⟩,⟨(R u27 Z1397 27),(R Z5693 u50 50),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R Z7345 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3208⟩,⟨⟨Z773,(R Z4636 u56 56),Z773,Z773⟩,⟨Z1544,(R Z6262 u104 104),Z1544,Z1544⟩,⟨Z2450,(R Z7662 u104 104),Z2450,Z2450⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3690,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5005,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6745,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,Z2834⟩,⟨⟨(R u74 Z497 74),(R Z3996 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1232,Z5375,Z1232,Z1232⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7076,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z681,(R Z4400 u50 50),Z681,Z681⟩,⟨(R u91 Z1429 91),(R Z5776 u50 50),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,Z7423,Z2345,Z2345⟩,Z3262⟩,⟨⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z6458,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2485 u104 104),Z7700,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3463⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3749,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u18 Z1108 18),Z5117,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6787,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2889⟩,⟨⟨(R u91 Z550 91),Z4096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5436,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z7123,Z2214,Z2214⟩,(R u121 Z3136 121)⟩,⟨⟨(R u70 Z711 70),Z4488,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1503,(R (R Z5858 u50 50) u56 56),Z1503,Z1503⟩,⟨Z2382,Z7456,Z2382,Z2382⟩,Z3294⟩,⟨⟨Z820,(R Z4774 u8 8),Z820,Z820⟩,⟨Z1618,Z6498,Z1618,Z1618⟩,⟨Z2639,Z7730,Z2639,Z2639⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z4837 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z6594,Z1651,Z1651⟩,⟨(R u101 Z2740 101),(R Z7807 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z345,Z3824,Z345,Z345⟩,⟨(R u85 Z1175 85),Z5192,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1969 37),(R Z6848 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z603 74),Z4224,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1383 91),Z5584,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),Z7172,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3195⟩,⟨⟨Z758,(R Z4576 u56 56),Z758,Z758⟩,⟨Z1528,Z6136,Z1528,Z1528⟩,⟨Z2431,(R Z7635 u104 104),Z2431,Z2431⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1000 18),(R (R Z4891 u8 8) u50 50),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1773,Z6662,Z1773,Z1773⟩,Z2800⟩,⟨⟨(R Z404 u104 104),Z3880,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1202,(R (R Z5299 u50 50) u56 56),Z1202,Z1202⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6876,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨Z650,Z4312,Z650,Z650⟩,⟨(R u27 Z1401 27),Z5736,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R Z7362 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3219⟩,⟨⟨Z777,Z4656,Z777,Z777⟩,⟨Z1548,Z6302,Z1548,Z1548⟩,⟨(R Z2460 u44 44),Z7673,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3432⟩⟩,⟨⟨⟨Z174,Z3696,Z174,Z174⟩,⟨(R u85 Z1070 85),Z5066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1828 52),Z6768,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2841⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4016 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1236,Z5380,Z1236,Z1236⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7081,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u70 Z699 70),Z4420,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R Z1469 u21 21),Z5787,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2353 u38 38),Z7429,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3268⟩,⟨⟨Z805,(R Z4720 u56 56),Z805,Z805⟩,⟨(R u91 Z1585 91),(R Z6464 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),(R Z7706 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3756,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u85 (R u70 Z1124 70) 85),(R Z5142 u50 50),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z1892 101),Z6792,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u91 Z558 91),Z4120,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5460 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),Z7139,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4512,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1507,Z5966,Z1507,Z1507⟩,⟨Z2390,(R Z7462 u104 104),Z2390,Z2390⟩,Z3299⟩,⟨⟨Z825,(R Z4787 u8 8),Z825,Z825⟩,⟨Z1626,(R Z6503 u104 104),Z1626,Z1626⟩,⟨(R Z2645 u116 116),(R Z7773 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R u91 Z970 91),(R Z4852 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,(R Z6605 u104 104),Z1655,Z1655⟩,⟨Z2753,(R Z7815 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z350 u69 69),Z3854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1180,Z5211,Z1180,Z1180⟩,⟨(R u37 Z1973 37),Z6854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4240 u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1388 91),Z5601,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),(R Z7299 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3199⟩,⟨⟨Z763,Z4592,Z763,Z763⟩,⟨Z1535,Z6150,Z1535,Z1535⟩,⟨Z2435,Z7641,Z2435,Z2435⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u52 (R u18 Z1004 18) 52),(R (R Z4899 u8 8) u56 56),(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨Z1799,Z6732,Z1799,Z1799⟩,Z2806⟩,⟨⟨(R Z429 u10 10),Z3885,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1222 u8 8),Z5330,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z7056,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),Z4332,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5741 u50 50),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z7369,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3236⟩,⟨⟨Z783,Z4672,Z783,Z783⟩,⟨(R u27 Z1554 27),(R Z6319 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z7679,Z2465,Z2465⟩,Z3441⟩⟩,⟨⟨⟨Z187,Z3719,Z187,Z187⟩,⟨(R u85 Z1079 85),Z5072,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u52 Z1837 52),Z6774,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2850⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4032 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1241,(R Z5403 u50 50),Z1241,Z1241⟩,⟨(R Z2194 u44 44),Z7112,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z703 74),Z4440,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1482 85),Z5850,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2371,Z7435,Z2371,Z2371⟩,Z3276⟩,⟨⟨Z809,(R Z4738 u8 8),Z809,Z809⟩,⟨(R u91 Z1592 91),Z6473,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7711 u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3762,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5154,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 Z1898 101),Z6823,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,⟨(R u74 Z1345 74),(R Z5467 u50 50),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2256 108),Z7144,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3158⟩,⟨⟨Z726,Z4528,Z726,Z726⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨Z2404,(R Z7467 u104 104),Z2404,Z2404⟩,Z3304⟩,⟨⟨Z829,(R Z4794 u8 8),Z829,Z829⟩,⟨Z1631,Z6524,Z1631,Z1631⟩,⟨(R u52 Z2657 52),Z7784,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 (R Z904 u2 2) 18),(R Z4815 u8 8),(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1642,(R Z6572 u104 104),Z1642,Z1642⟩,⟨(R u37 Z2703 37),Z7790,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5176,Z1148,Z1148⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6830,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4176 u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1372 27),(R Z5497 u50 50),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2261 108),(R Z7151 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3181⟩,⟨⟨Z739,Z4548,Z739,Z739⟩,⟨Z1519,Z6018,Z1519,Z1519⟩,⟨Z2416,Z7480,Z2416,Z2416⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),(R Z4863 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6618 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2779 u38 38) u50 50) u56 56),Z7836,(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R (R Z2779 u38 38) u50 50) u56 56)⟩⟩,⟨⟨Z384,Z3863,Z384,Z384⟩,⟨(R u85 Z1188 85),Z5221,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1998 101),(R Z6861 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨Z1394,Z5656,Z1394,Z1394⟩,⟨(R u37 Z2278 37),Z7340,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3205⟩,⟨⟨Z770,Z4620,Z770,Z770⟩,⟨Z1540,Z6246,Z1540,Z1540⟩,⟨Z2444,Z7658,Z2444,Z2444⟩,Z3382⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,⟨(R Z1036 u82 82),(R Z4931 u50 50),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1817,(R Z6740 u104 104),Z1817,Z1817⟩,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z450 65),(R Z3980 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5370,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u34 Z2134 34),Z7071,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z671,Z4384,Z671,Z671⟩,⟨(R u91 Z1426 91),Z5771,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,(R Z7376 u104 104),Z2336,Z2336⟩,Z3258⟩,⟨⟨Z793,(R Z4692 u50 50),Z793,Z793⟩,⟨(R u27 Z1565 27),Z6341,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2474 108),Z7687,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3449⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3745,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5096 u50 50),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6782,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2857⟩,⟨⟨(R u27 Z531 27),Z4052,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1246,Z5415,Z1246,Z1246⟩,⟨(R u108 Z2203 108),Z7119,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4472,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1500,(R Z5855 u50 50),Z1500,Z1500⟩,⟨Z2379,Z7443,Z2379,Z2379⟩,(R Z3290 u56 56)⟩,⟨⟨Z817,(R Z4770 u8 8),Z817,Z817⟩,⟨Z1608,Z6488,Z1608,Z1608⟩,⟨Z2594,Z7724,Z2594,Z2594⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u50 50),(R Z4828 u8 8),(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨Z1648,Z6584,Z1648,Z1648⟩,⟨(R u101 Z2734 101),(R Z7803 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z335,Z3818,Z335,Z335⟩,⟨(R Z1170 u21 21),(R Z5181 u50 50),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),Z6836,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u108 Z598 108),Z4204,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1380 91),Z5529,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),Z7162,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3192⟩,⟨⟨Z754,Z4564,Z754,Z754⟩,⟨Z1525,Z6122,Z1525,Z1525⟩,⟨Z2427,Z7487,Z2427,Z2427⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z992 18),(R (R Z4885 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R Z6626 u104 104),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,Z2794⟩,⟨⟨(R u70 Z391 70),Z3874,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1194,(R Z5264 u56 56),Z1194,Z1194⟩,⟨(R (R Z2032 u38 38) u56 56),Z6872,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2974 121)⟩,⟨⟨Z644,(R Z4300 u56 56),Z644,Z644⟩,⟨(R u27 Z1398 27),Z5715,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z7350,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3209⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨Z1545,(R Z6263 u104 104),Z1545,Z1545⟩,⟨Z2451,(R Z7664 u104 104),Z2451,Z2451⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3691,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1040 u116 116),Z5058,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u34 Z1822 34),Z6746,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2837⟩,⟨⟨(R u74 Z498 74),(R Z4004 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1233,(R Z5376 u50 50),Z1233,Z1233⟩,⟨(R u74 Z2150 74),Z7077,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z687,(R Z4408 u56 56),Z687,Z687⟩,⟨(R u91 Z1430 91),(R Z5779 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,Z7425,Z2348,Z2348⟩,Z3264⟩,⟨⟨(R Z801 u8 8),Z4708,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),(R Z6461 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2499 57),Z7702,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3750,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1110,Z5120,Z1110,Z1110⟩,⟨(R u101 Z1889 101),Z6788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2894⟩,⟨⟨(R u91 Z554 91),(R Z4100 u50 50),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5447,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,Z7125,Z2222,Z2222⟩,(R u121 Z3137 121)⟩,⟨⟨(R u70 Z712 70),(R Z4492 u50 50),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1504,(R (R Z5859 u50 50) u56 56),Z1504,Z1504⟩,⟨Z2387,Z7458,Z2387,Z2387⟩,Z3295⟩,⟨⟨Z822,(R (R Z4778 u8 8) u50 50),Z822,Z822⟩,⟨Z1620,Z6500,Z1620,Z1620⟩,⟨(R Z2641 u116 116),Z7732,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z6596,Z1652,Z1652⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7809 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3830,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1176 85),Z5198,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1970 37),Z6850,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4228,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1384 91),Z5585,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z7295,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3196⟩,⟨⟨Z759,Z4580,Z759,Z759⟩,⟨Z1529,(R Z6138 u104 104),Z1529,Z1529⟩,⟨Z2432,Z7637,Z2432,Z2432⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1001 18),(R (R Z4892 u8 8) u50 50),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1787 u33 33),Z6666,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2802⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1203,Z5316,Z1203,Z1203⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6877,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨Z654,Z4320,Z654,Z654⟩,⟨(R u27 Z1402 27),Z5737,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z7365,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3232⟩,⟨⟨Z778,(R Z4660 u56 56),Z778,Z778⟩,⟨Z1550,Z6314,Z1550,Z1550⟩,⟨(R Z2461 u44 44),Z7675,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3433⟩⟩,⟨⟨⟨Z184,Z3713,Z184,Z184⟩,⟨(R u85 Z1073 85),(R Z5067 u50 50),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u52 (R u34 Z1830 34) 52),Z6770,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,Z2842⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4020 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1237,Z5381,Z1237,Z1237⟩,⟨(R u74 Z2162 74),Z7107,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u108 Z3097 108)⟩,⟨⟨Z700,Z4424,Z700,Z700⟩,⟨Z1470,Z5829,Z1470,Z1470⟩,⟨(R Z2354 u38 38),Z7431,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3270⟩,⟨⟨Z806,Z4724,Z806,Z806⟩,⟨(R u91 Z1586 91),Z6469,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R Z7707 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z3757,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u85 Z1125 85),(R Z5144 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1894 101),Z6818,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2909 u104 104)⟩,⟨⟨Z560,Z4129,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5461,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z7140,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z716 74),Z4516,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1508,Z5970,Z1508,Z1508⟩,⟨Z2392,(R Z7463 u104 104),Z2392,Z2392⟩,Z3300⟩,⟨⟨Z826,(R Z4788 u8 8),Z826,Z826⟩,⟨Z1627,(R Z6504 u104 104),Z1627,Z1627⟩,⟨Z2646,(R Z7774 u104 104),Z2646,Z2646⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3603,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),(R (R Z4853 u8 8) u50 50),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,(R Z6606 u104 104),Z1656,Z1656⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),(R Z7816 u104 104),(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1183,Z5215,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z6855,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z609 108),Z4244,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1389 91),(R Z5602 u50 50),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),Z7304,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3200⟩,⟨⟨Z764,(R Z4600 u50 50),Z764,Z764⟩,⟨Z1536,Z6158,Z1536,Z1536⟩,⟨Z2437,Z7642,Z2437,Z2437⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z4910,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1812,Z6733,Z1812,Z1812⟩,Z2821⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3886,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1223 u56 56),Z5341,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2106 121),Z7057,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4344,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z5750,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R Z7371 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3245⟩,⟨⟨Z784,(R Z4676 u50 50),Z784,Z784⟩,⟨(R u27 Z1558 27),(R Z6320 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2467 108),Z7680,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3722,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5077,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1853 108),Z6776,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2853⟩,⟨⟨Z512,(R (R Z4036 u8 8) u56 56),Z512,Z512⟩,⟨Z1242,(R (R Z5404 u50 50) u56 56),Z1242,Z1242⟩,⟨(R Z2195 u44 44),Z7113,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z704 74),(R Z4448 u50 50),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1483,Z5851,Z1483,Z1483⟩,⟨Z2374,(R Z7436 u104 104),Z2374,Z2374⟩,Z3277⟩,⟨⟨Z811,(R Z4751 u8 8),Z811,Z811⟩,⟨(R u91 Z1596 91),Z6474,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z7718,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3489⟩⟩,⟨⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u70 Z1135 70),(R Z5159 u50 50),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1899 101),Z6824,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4160,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u74 Z1352 74),Z5470,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2257 108),(R Z7146 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3172⟩,⟨⟨Z728,(R Z4532 u50 50),Z728,Z728⟩,⟨Z1513,(R Z5998 u104 104),Z1513,Z1513⟩,⟨Z2406,Z7474,Z2406,Z2406⟩,Z3305⟩,⟨⟨Z830,(R Z4796 u8 8),Z830,Z830⟩,⟨Z1635,Z6526,Z1635,Z1635⟩,⟨(R u52 Z2667 52),Z7785,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3578,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u18 (R Z906 u2 2) 18) u50 50),(R Z4816 u8 8),(R (R u18 (R Z906 u2 2) 18) u50 50),(R (R u18 (R Z906 u2 2) 18) u50 50)⟩,⟨Z1645,Z6578,Z1645,Z1645⟩,⟨(R u37 Z2708 37),Z7794,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3814,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,(R Z5178 u50 50),Z1158,Z1158⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z6831 u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z592 74),Z4180,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1377 27),Z5506,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z7158,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3186⟩,⟨⟨Z747,Z4552,Z747,Z747⟩,⟨Z1520,Z6022,Z1520,Z1520⟩,⟨Z2418,Z7481,Z2418,Z2418⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),(R Z4866 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6620 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2781,Z7840,Z2781,Z2781⟩⟩,⟨⟨Z385,Z3864,Z385,Z385⟩,⟨(R u85 Z1189 85),Z5237,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1999 101),(R Z6862 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R u27 Z1395 27),(R Z5657 u50 50),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),Z7342,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3206⟩,⟨⟨Z771,Z4624,Z771,Z771⟩,⟨Z1541,Z6258,Z1541,Z1541⟩,⟨Z2445,Z7659,Z2445,Z2445⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3670,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4946 u50 50),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1818,Z6742,Z1818,Z1818⟩,(R Z2831 u56 56)⟩,⟨⟨(R u74 Z488 74),(R Z3984 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1229,Z5372,Z1229,Z1229⟩,⟨(R (R Z2140 u10 10) u44 44),Z7073,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z674,Z4388,Z674,Z674⟩,⟨(R u91 Z1427 91),(R Z5774 u50 50),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,Z7386,Z2341,Z2341⟩,Z3259⟩,⟨⟨Z796,(R Z4696 u56 56),Z796,Z796⟩,⟨(R u27 Z1566 27),Z6343,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R Z7697 u104 104),Z2477,Z2477⟩,Z3456⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3746,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z6784,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2858⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1247,Z5417,Z1247,Z1247⟩,⟨(R u108 Z2205 108),(R Z7120 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z709 74),Z4476,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,(R Z5856 u50 50),Z1501,Z1501⟩,⟨Z2380,(R Z7453 u104 104),Z2380,Z2380⟩,Z3291⟩,⟨⟨Z818,(R Z4771 u8 8),Z818,Z818⟩,⟨Z1614,Z6490,Z1614,Z1614⟩,⟨(R u52 Z2600 52),Z7725,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z4829 u8 8),Z936,Z936⟩,⟨Z1649,Z6590,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7805 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z336,Z3820,Z336,Z336⟩,⟨Z1173,(R Z5189 u56 56),Z1173,Z1173⟩,⟨(R u37 Z1961 37),Z6837,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u108 Z600 108),Z4212,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),Z5548,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),Z7164,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3193⟩,⟨⟨Z755,(R Z4568 u50 50),Z755,Z755⟩,⟨Z1526,Z6124,Z1526,Z1526⟩,⟨Z2429,Z7488,Z2429,Z2429⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R Z4887 u8 8),Z995,Z995⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R Z6628 u104 104),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,Z2795⟩,⟨⟨(R u70 Z393 70),Z3875,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1199,(R Z5292 u50 50),Z1199,Z1199⟩,⟨(R (R Z2033 u8 8) u38 38),Z6873,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z645,Z4304,Z645,Z645⟩,⟨(R u27 Z1399 27),(R Z5734 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z7351,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210⟩,⟨⟨Z775,Z4648,Z775,Z775⟩,⟨Z1546,(R Z6264 u104 104),Z1546,Z1546⟩,⟨Z2455,(R Z7665 u104 104),Z2455,Z2455⟩,Z3390⟩⟩,⟨⟨⟨Z172,Z3692,Z172,Z172⟩,⟨(R (R Z1041 u82 82) u116 116),Z5059,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u52 Z1824 52),Z6747,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2839⟩,⟨⟨(R u74 Z501 74),(R Z4008 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1234,(R Z5378 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2155 108),Z7079,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3052⟩,⟨⟨(R Z694 u10 10),Z4412,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1447,(R Z5783 u56 56),Z1447,Z1447⟩,⟨(R Z2350 u38 38),(R Z7426 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨(R Z802 u8 8),(R Z4712 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6462 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7703,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3752,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u18 Z1113 18),Z5131,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1890 101),Z6790,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2900⟩,⟨⟨(R u91 Z555 91),(R Z4108 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5457,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),Z7127,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z713,(R Z4500 u56 56),Z713,Z713⟩,⟨Z1505,(R Z5863 u56 56),Z1505,Z1505⟩,⟨Z2388,Z7459,Z2388,Z2388⟩,Z3297⟩,⟨⟨Z823,(R Z4782 u8 8),Z823,Z823⟩,⟨Z1621,(R Z6501 u104 104),Z1621,Z1621⟩,⟨(R Z2642 u116 116),(R Z7770 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3598,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),(R Z4839 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z6598,Z1653,Z1653⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7810 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3833,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1177 85),(R Z5202 u50 50),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1971 37),Z6851,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z605 74),(R Z4232 u50 50),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1385 91),Z5591,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z7296,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3197⟩,⟨⟨Z760,Z4584,Z760,Z760⟩,⟨Z1530,(R Z6140 u104 104),Z1530,Z1530⟩,⟨Z2433,Z7638,Z2433,Z2433⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R (R Z4894 u8 8) u56 56),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R Z1788 u33 33),Z6702,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2803⟩,⟨⟨(R u1 Z417 1),Z3882,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,Z5317,Z1206,Z1206⟩,⟨(R u57 Z2067 57),Z6881,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z656,Z4324,Z656,Z656⟩,⟨(R u27 Z1403 27),(R (R Z5739 u50 50) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z7367,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨Z780,Z4664,Z780,Z780⟩,⟨Z1551,(R Z6317 u104 104),Z1551,Z1551⟩,⟨(R u108 Z2462 108),Z7676,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3434⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R u85 Z1075 85),(R Z5069 u56 56),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u34 Z1831 34),(R Z6771 u104 104),(R u34 Z1831 34),(R u34 Z1831 34)⟩,Z2843⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4024 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1238,(R Z5397 u50 50),Z1238,Z1238⟩,⟨Z2170,Z7109,Z2170,Z2170⟩,(R Z3100 u116 116)⟩,⟨⟨Z701,Z4428,Z701,Z701⟩,⟨(R u85 Z1475 85),(R (R Z5839 u50 50) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2355 u38 38),Z7432,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3271⟩,⟨⟨Z807,Z4728,Z807,Z807⟩,⟨(R u91 Z1590 91),Z6470,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R Z7709 u104 104),Z2537,Z2537⟩,Z3473⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3758,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u85 (R u70 Z1129 70) 85),Z5146,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 Z1895 101),Z6820,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z7142,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u70 Z717 70),Z4520,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨Z2398,(R Z7465 u104 104),Z2398,Z2398⟩,Z3301⟩,⟨⟨Z827,(R Z4789 u8 8),Z827,Z827⟩,⟨Z1628,Z6510,Z1628,Z1628⟩,⟨(R u52 Z2655 52),(R Z7775 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3604,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z973 91),(R (R Z4855 u8 8) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,(R Z6607 u104 104),Z1657,Z1657⟩,⟨(R (R (R Z2776 u38 38) u50 50) u56 56),(R Z7817 u104 104),(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R (R Z2776 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u70 Z380 70),Z3859,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1184,(R Z5216 u50 50),Z1184,Z1184⟩,⟨(R u101 Z1995 101),(R Z6857 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2946⟩,⟨⟨(R u108 Z610 108),Z4252,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),Z5606,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2274 108),(R Z7335 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3201⟩,⟨⟨Z765,Z4604,Z765,Z765⟩,⟨Z1537,Z6160,Z1537,Z1537⟩,⟨Z2438,(R Z7652 u104 104),Z2438,Z2438⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u52 Z1008 52),Z4914,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1813,Z6736,Z1813,Z1813⟩,Z2824⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3888,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5352,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z7059,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z668 u69 69),(R Z4348 u50 50),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),Z5751,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,(R Z7372 u104 104),Z2325,Z2325⟩,Z3247⟩,⟨⟨Z787,(R (R Z4680 u50 50) u56 56),Z787,Z787⟩,⟨(R u27 Z1559 27),Z6332,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2468 108),Z7681,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3445⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3724,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5078,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6777,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,Z2854⟩,⟨⟨(R u27 Z518 27),(R Z4040 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1243,(R Z5405 u50 50),Z1243,Z1243⟩,⟨(R u108 Z2197 108),Z7115,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z705 70),(R Z4456 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u85 Z1487 85),Z5852,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2376,Z7439,Z2376,Z2376⟩,Z3280⟩,⟨⟨Z812,(R (R Z4764 u8 8) u56 56),Z812,Z812⟩,⟨(R u91 Z1597 91),Z6482,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z7720,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3491⟩⟩,⟨⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1136,(R Z5172 u50 50),Z1136,Z1136⟩,⟨(R u101 Z1901 101),Z6826,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4164,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1355 u82 82),(R Z5494 u50 50),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2258 108),(R Z7147 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3173⟩,⟨⟨Z729,Z4536,Z729,Z729⟩,⟨Z1514,(R Z5999 u104 104),Z1514,Z1514⟩,⟨Z2411,Z7476,Z2411,Z2411⟩,Z3307⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4802 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,Z6530,Z1636,Z1636⟩,⟨(R (R u52 (R Z2670 u50 50) 52) u56 56),Z7786,(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R u52 (R Z2670 u50 50) 52) u56 56)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u18 (R Z907 u2 2) 18) u50 50),(R Z4826 u8 8),(R (R u18 (R Z907 u2 2) 18) u50 50),(R (R u18 (R Z907 u2 2) 18) u50 50)⟩,⟨Z1646,Z6580,Z1646,Z1646⟩,⟨(R u37 Z2712 37),Z7795,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z326,Z3816,Z326,Z326⟩,⟨Z1167,(R (R Z5179 u50 50) u56 56),Z1167,Z1167⟩,⟨Z1958,Z6833,Z1958,Z1958⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z593 74),Z4188,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1378 91),Z5507,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),Z7160,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3187⟩,⟨⟨Z749,Z4556,Z749,Z749⟩,⟨Z1522,Z6106,Z1522,Z1522⟩,⟨Z2420,Z7482,Z2420,Z2420⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z4867 u8 8),Z985,Z985⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R Z6622 u104 104),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,⟨Z2790,Z7846,Z2790,Z2790⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R u85 Z1190 85),(R Z5241 u50 50),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2000 101),Z6869,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z642,(R Z4292 u50 50),Z642,Z642⟩,⟨(R u27 Z1396 27),Z5691,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z7344,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3207⟩,⟨⟨Z772,(R Z4628 u50 50),Z772,Z772⟩,⟨Z1542,(R Z6261 u104 104),Z1542,Z1542⟩,⟨Z2449,(R Z7661 u104 104),Z2449,Z2449⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3689,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4981,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u34 Z1819 34),Z6743,(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2833⟩,⟨⟨(R u74 Z492 74),(R Z3988 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1231,Z5373,Z1231,Z1231⟩,⟨(R u108 Z2144 108),(R Z7074 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z675,Z4396,Z675,Z675⟩,⟨(R u91 Z1428 91),(R (R Z5775 u50 50) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,Z7389,Z2342,Z2342⟩,Z3260⟩,⟨⟨(R Z798 u8 8),Z4700,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z6450,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2480 108),Z7699,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3460⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3747,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 Z1106 18),Z5104,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1886 37),(R Z6785 u104 104),(R u37 Z1886 37),(R u37 Z1886 37)⟩,Z2887⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5420,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,Z7122,Z2207,Z2207⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z710 74),Z4484,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1502,(R (R Z5857 u50 50) u56 56),Z1502,Z1502⟩,⟨Z2381,Z7455,Z2381,Z2381⟩,Z3292⟩,⟨⟨Z819,(R Z4772 u8 8),Z819,Z819⟩,⟨Z1617,Z6492,Z1617,Z1617⟩,⟨Z2632,Z7726,Z2632,Z2632⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z4835 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z6592,Z1650,Z1650⟩,⟨(R u101 Z2738 101),(R Z7806 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R Z1174 u21 21),Z5191,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1962 37),Z6838,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z602 74),Z4216,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1382 91),Z5569,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),Z7170,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3194⟩,⟨⟨Z757,Z4572,Z757,Z757⟩,⟨Z1527,Z6134,Z1527,Z1527⟩,⟨Z2430,Z7634,Z2430,Z2430⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 Z999 52),(R (R (R Z4890 u8 8) u50 50) u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,Z2797⟩,⟨⟨Z396,Z3879,Z396,Z396⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6875,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2976 121)⟩,⟨⟨Z647,Z4308,Z647,Z647⟩,⟨(R u27 Z1400 27),Z5735,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z7352,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩,⟨⟨Z776,(R Z4652 u50 50),Z776,Z776⟩,⟨Z1547,Z6270,Z1547,Z1547⟩,⟨(R Z2458 u44 44),(R Z7666 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3403⟩⟩,⟨⟨⟨Z173,Z3694,Z173,Z173⟩,⟨(R u85 Z1069 85),Z5065,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1825,Z6767,Z1825,Z1825⟩,Z2840⟩,⟨⟨(R u74 Z504 74),(R Z4012 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7080,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u74 Z698 74),Z4416,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1450,Z5786,Z1450,Z1450⟩,⟨(R Z2351 u38 38),Z7428,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3267⟩,⟨⟨(R Z803 u8 8),(R Z4716 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),(R Z6463 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z7704,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3754,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u85 Z1123 85),Z5141,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1891 101),Z6791,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5458 u50 50),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),(R Z7137 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4504,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1506,Z5958,Z1506,Z1506⟩,⟨Z2389,Z7460,Z2389,Z2389⟩,Z3298⟩,⟨⟨Z824,(R Z4786 u8 8),Z824,Z824⟩,⟨Z1622,(R Z6502 u104 104),Z1622,Z1622⟩,⟨(R Z2644 u116 116),(R Z7771 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3599,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z967 91),(R (R Z4843 u8 8) u50 50),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z6600,Z1654,Z1654⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7811 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3835,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1178 85),Z5208,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1972 37),Z6853,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4236,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1387 91),Z5598,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z7298,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3198⟩,⟨⟨Z761,Z4588,Z761,Z761⟩,⟨Z1534,Z6146,Z1534,Z1534⟩,⟨Z2434,Z7640,Z2434,Z2434⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1003 18),(R Z4895 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1789 u33 33),Z6706,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2804⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,(R Z5321 u50 50),Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z7053,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z660,Z4328,Z660,Z660⟩,⟨(R u27 Z1404 27),(R Z5740 u50 50),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z7368,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234⟩,⟨⟨Z781,Z4668,Z781,Z781⟩,⟨Z1553,(R Z6318 u104 104),Z1553,Z1553⟩,⟨Z2464,Z7677,Z2464,Z2464⟩,Z3437⟩⟩,⟨⟨⟨Z186,Z3718,Z186,Z186⟩,⟨(R u85 Z1077 85),Z5070,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6773,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,Z2847⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4028 u8 8) u50 50),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1240,Z5401,Z1240,Z1240⟩,⟨(R Z2193 u44 44),(R Z7110 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3105⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4432,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u85 Z1481 85),(R Z5848 u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2361,Z7433,Z2361,Z2361⟩,Z3274⟩,⟨⟨Z808,Z4732,Z808,Z808⟩,⟨(R u91 Z1591 91),Z6471,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7710 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3760,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u85 Z1130 85),(R Z5151 u50 50),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1896 101),(R Z6821 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,⟨(R Z1330 u10 10),Z5463,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2255 108),Z7143,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3155⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨Z1511,Z5986,Z1511,Z1511⟩,⟨Z2401,(R Z7466 u104 104),Z2401,Z2401⟩,Z3303⟩,⟨⟨Z828,(R (R Z4793 u8 8) u50 50),Z828,Z828⟩,⟨Z1629,Z6522,Z1629,Z1629⟩,⟨(R u52 Z2656 52),Z7782,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z977 91),(R Z4857 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,(R Z6608 u104 104),Z1658,Z1658⟩,⟨(R (R Z2777 u38 38) u56 56),Z7834,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z381 70),Z3860,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u85 Z1186 85),(R Z5218 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1996 101),(R Z6858 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z611 108),Z4272,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),Z5636,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2275 108),Z7337,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3202⟩,⟨⟨Z766,(R Z4608 u56 56),Z766,Z766⟩,⟨Z1538,Z6162,Z1538,Z1538⟩,⟨Z2439,Z7654,Z2439,Z2439⟩,Z3355⟩⟩,⟨⟨⟨Z139,Z3663,Z139,Z139⟩,⟨Z1021,Z4922,Z1021,Z1021⟩,⟨Z1814,Z6737,Z1814,Z1814⟩,(R Z2827 u56 56)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3934,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5366,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2112,(R Z7060 u104 104),Z2112,Z2112⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4360,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),Z5758,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R Z7374 u104 104),Z2329,Z2329⟩,Z3251⟩,⟨⟨Z789,(R Z4684 u50 50),Z789,Z789⟩,⟨(R u27 Z1560 27),Z6338,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2471,Z7685,Z2471,Z2471⟩,Z3446⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3742,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5082 u50 50),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6778,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2855⟩,⟨⟨(R u27 Z522 27),(R Z4044 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,(R Z5408 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2198 108),Z7116,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z706 70),Z4460,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u85 Z1493 85),(R (R Z5853 u50 50) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z7441,Z2377,Z2377⟩,Z3283⟩,⟨⟨Z813,(R Z4766 u8 8),Z813,Z813⟩,⟨(R u91 Z1598 91),Z6484,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7721,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3495⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u70 Z1137 70),(R Z5174 u56 56),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6827,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4168 u50 50),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),(R (R Z5495 u50 50) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2259 108),(R Z7149 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3174⟩,⟨⟨Z732,(R Z4540 u56 56),Z732,Z732⟩,⟨Z1515,(R Z6000 u104 104),Z1515,Z1515⟩,⟨Z2414,Z7477,Z2414,Z2414⟩,Z3308⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4807 u8 8) u50 50),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,Z6532,Z1640,Z1640⟩,⟨(R (R u52 (R Z2673 u50 50) 52) u56 56),Z7788,(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R u52 (R Z2673 u50 50) 52) u56 56)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28674 ok28674)
