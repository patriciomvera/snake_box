import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37657 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522875) (lf 90119) (lf 90119)) (node (lf 11745468579) (lf 131956428505099) (lf 11745468579) (lf 11745468579)) (node (lf 56630687899719) (lf 1080969476167958586) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 6493947545257412608012) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206988891270258698) (lf 3178861) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751766673) (lf 131953073455150) (lf 106114751766673) (lf 106114751766673)) (node (lf 184723389923400) (lf 882803942382665736) (lf 184723389923400) (lf 184723389923400)) (node (lf 9224480056518695862450) (lf 7231970438291049119770) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253513) (lf 878304192119652376) (lf 1253513) (lf 1253513)) (node (lf 12416524441) (lf 8412471988117571960860) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 1153019922709741616) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768237) (lf 999895881682239536) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12953313425) (lf 1026927928967725100) (lf 12953313425) (lf 12953313425)) (node (lf 4362592315) (lf 7822320299542938452008) (lf 4362592315) (lf 4362592315)) (node (lf 1585337444088922192) (lf 6936606350433440595976) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 9482770506746634698944) (lf 9445732873716808532038) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 4094009357) (lf 138554572242955) (lf 4094009357) (lf 4094009357)) (node (lf 44535120453641) (lf 1135039060378615872) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441399468076) (lf 8707655913298387664908) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 113261375897734) (lf 3539315) (lf 113261375897734) (lf 113261375897734)) (node (lf 1482931) (lf 131954818285640) (lf 1482931) (lf 1482931)) (node (lf 7852499029) (lf 882782497342382092) (lf 7852499029) (lf 7852499029)) (node (lf 16443547829) (lf 8191246166121964421146) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610971) (lf 1080969474154692636) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725987057755) (lf 1112497972765573188) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 891816087694917692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880251736208) (lf 1008913530995081268) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 8707556831907562078216) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 1062970465721352284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3260753) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1008892088102420508) (lf 61026184060967) (lf 61026184060967)) (node (lf 876635) (lf 1144046260170244168) (lf 876635) (lf 876635)) (node (lf 69826438324271) (lf 882782500161093644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 1135032460087623780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038151) (lf 135799082172428) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 1153006175593021466) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684861595) (lf 878300893987373086) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 1144046257217454108) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 108863664291910) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153061708849987774) (lf 1153024867290693692) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315106070263595042) (lf 954870336271843392) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 12953575613) (lf 1080969475228434476) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079493) (lf 8191201120230085984264) (lf 134706081079493) (lf 134706081079493)) (lf 3522841))) (node (node (node (lf 110512261111941) (lf 3162463) (lf 110512261111941) (lf 110512261111941)) (node (lf 11215908654132681343016) (lf 1008898685172187176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 1117024664285020260) (lf 15906611405) (lf 15906611405)) (node (lf 679987) (lf 9445723834631716569100) (lf 679987) (lf 679987))) (node (node (lf 2080563219) (lf 107214464483380) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 1080981568514342936) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 1112492473865175088) (lf 15101239449) (lf 15101239449)) (node (lf 17114816699) (lf 891809488611885104) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819095707) (lf 900827139132686376) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 6862999535715749363752) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424395685918) (lf 12013387856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002337) (lf 8707863109667572662340) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486285992611741450374) (lf 1135017070347386952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1080987067548958766) (lf 1614019) (lf 1614019)) (node (lf 6913040457) (lf 9445624753240890982408) (lf 6913040457) (lf 6913040457)) (lf 3309861)))) (node (node (node (node (lf 286731) (lf 3326269) (lf 286731) (lf 286731)) (node (lf 102266259734690) (lf 1135030264486920288) (lf 102266259734690) (lf 102266259734690)) (node (lf 127007486189767) (lf 1080989267377553466) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941739) (lf 693631313797922828) (lf 1941739) (lf 1941739))) (node (node (lf 774704907479523460) (lf 3309933) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607913) (lf 131953476108340) (lf 132504104607913) (lf 132504104607913)) (node (lf 102157552558725185994768402) (lf 1112497968739041288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131061) (lf 8707709964190497603610) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 103359462211635) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 1153018270220927024) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953297049) (lf 1135014320024813612) (lf 12953297049) (lf 12953297049)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 8117197971152999383048) (lf 15101321437) (lf 15101321437)) (node (lf 3195139) (lf 999920069864292432) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 12685025453) (lf 1135043458626453624) (lf 12685025453) (lf 12685025453)) (node (lf 4899512329) (lf 8486511190180933402696) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091621) (lf 7305757406889440149516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (node (lf 1482805) (lf 1008922874427998292) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 891789696731340812) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 990876586591518746) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 963877533110681628) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026805) (lf 1080980469271134236) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 135802840023108) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 1062952873400860732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1116999922052169780) (lf 319523) (lf 319523)) (node (lf 9371810785588751483038) (lf 1080990365681238056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8634112179769926238370) (lf 7231916385199915925512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685))) (node (node (node (lf 1630343) (lf 3342675) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1134992877669023772) (lf 12819243183) (lf 12819243183)) (node (lf 1794253) (lf 1080987070233313366) (lf 1794253) (lf 1794253)) (node (lf 13503584176538449985582) (lf 8191246158425383026700) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3557007385) (lf 3539327) (lf 3557007385) (lf 3557007385)) (node (lf 1515671) (lf 138554572406908) (lf 1515671) (lf 1515671)) (node (lf 15101255893) (lf 882803943590625306) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 8117414165925346115632) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684861581) (lf 954870333990141982) (lf 12684861581) (lf 12684861581)) (node (lf 95509714816837451367415836) (lf 9150341752166807830558) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976811278492) (lf 1062958375723958342) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841377) (lf 8707755023276515573828) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912548903) (lf 1035935129564659776) (lf 6912548903) (lf 6912548903)) (node (lf 12953559225) (lf 1080987067414741036) (lf 12953559225) (lf 12953559225)) (node (lf 134155788370116) (lf 7305793433487435923464) (lf 134155788370116) (lf 134155788370116)) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3342687) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381414440) (lf 1134999474738790440) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465223) (lf 1135039062928752742) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 1062926485256241164) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 116561319952468) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 1135039057694261272) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 1112496871911751728) (lf 16711950537) (lf 16711950537)) (node (lf 70926889607277) (lf 891809490625151024) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1564831) (lf 1026927928699289640) (lf 1564831) (lf 1564831)) (node (lf 139101174472861) (lf 8412526037910170271784) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 1062970470351863900) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358904033) (lf 9445795923012080205892) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 401449) (lf 1026937276360065108) (lf 401449) (lf 401449)) (node (lf 1613893) (lf 1080969475765305396) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 74774173319176) (lf 6912811049) (lf 6912811049)) (lf 3211569)))) (node (node (node (node (lf 9518817198302440800262) (lf 3440961) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 128655344124066) (lf 1117018065000661092) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 693631315811188748) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497320616) (lf 131953878761530) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698602707) (lf 135798813491208) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 882790194729222170) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 131954482806808) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104750433446281242) (lf 1080959578549895196) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967070931) (lf 999902483382517820) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719037) (lf 8191237177614407335996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075613) (lf 878307492130979886) (lf 15101075613) (lf 15101075613)) (node (lf 8523341871) (lf 1080980470076440616) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 9445363544462503018504) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 1062971565098647632) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 900803498022076440) (lf 15906349229) (lf 15906349229)) (node (lf 13490512009) (lf 9371954905720602493000) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 8707709956493916209164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316510998665) (lf 3187075) (lf 97316510998665) (lf 97316510998665)) (node (lf 103366442524850) (lf 1026943870007279712) (lf 103366442524850) (lf 103366442524850)) (node (lf 1098999269653364932) (lf 76971183071244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 1153006175592775706) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 131951864864796) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 999906877402497092) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 69826438225983) (lf 8707854098070271393852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6778429475) (lf 900827140340645946) (lf 6778429475) (lf 6778429475)) (node (lf 70922862567473) (lf 1135039058768003112) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852630117) (lf 8191147077034557440008) (lf 7852630117) (lf 7852630117)) (lf 3195157))) (node (node (node (lf 22541666164743) (lf 3424599) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433767) (lf 1008893187614048286) (lf 1433767) (lf 1433767)) (node (lf 1925327) (lf 9371981940512506298464) (lf 1925327) (lf 1925327)) (node (lf 140753663525040) (lf 990868890010124300) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1243022086335823890) (lf 107212585435160) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1466519) (lf 7379454317788934766616) (lf 1466519) (lf 1466519)) (node (lf 15101255881) (lf 990890334647713818) (lf 15101255881) (lf 15101255881)) (node (lf 8523833403) (lf 9445579739234849751088) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 1035935127282958366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 6641602578033813061672) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 108859638005830) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023611969) (lf 999906875724660804) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11342766243) (lf 1144021520621748288) (lf 11342766243) (lf 11342766243)) (node (lf 12953526449) (lf 9298194935630231552044) (lf 12953526449) (lf 12953526449)) (node (lf 7449927751) (lf 8707745983091911983112) (lf 7449927751) (lf 7449927751)) (lf 3359007))) (node (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783081) (lf 954857688666898476) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 630578718045208584) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7231916395095520575514) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 126456924602470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 8264852999531353325596) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 135801497845808) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889361469) (lf 1062946276331094064) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14966579351) (lf 1116999921246863400) (lf 14966579351) (lf 14966579351)) (node (lf 139100905906333) (lf 7084387486198430908456) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 1062971569863491678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224686305) (lf 108859033780294) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 97318121824393) (lf 1135023667417153620) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459221260487139394) (lf 1080987067951611956) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8120770601) (lf 990866692194926600) (lf 8120770601) (lf 8120770601)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 7315267629) (lf 1117019164512288870) (lf 7315267629) (lf 7315267629)) (node (lf 44535120453701) (lf 9371954901322555981888) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399517284) (lf 7305703363693911605260) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95668115996806) (lf 3391859) (lf 95668115996806) (lf 95668115996806)) (node (lf 8855301943827363070096) (lf 131954281414720) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1744981) (lf 135798813736968) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 882790196742488090) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073885339) (lf 878288799225069596) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 8486313007608072929308) (lf 12685107355) (lf 12685107355)) (node (lf 16846119067) (lf 103366106398780) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 891816085681651772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075601) (lf 878304193998700596) (lf 15101075601) (lf 15101075601)) (node (lf 12953575583) (lf 1080987067146305576) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 7305604282303086018568) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 1153051255569743952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 837755302262030364) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 1080990367828721736) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 882782498147827724) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 221203) (lf 3416479) (lf 221203) (lf 221203)) (node (lf 134153036538034) (lf 1144037460319125600) (lf 134153036538034) (lf 134153036538034)) (node (lf 12618104422856248672278) (lf 1112510063635562508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034745) (lf 9445723842328297963546) (lf 8658034745) (lf 8658034745))) (node (node (lf 6241624093) (lf 1144021518205829148) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 1080990364875931676) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 107764152909892) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358756543) (lf 999902478752006204) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6778429485) (lf 131954483085370) (lf 6778429485) (lf 6778429485)) (node (lf 11806492703664705601592) (lf 9372080988917983051816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827461) (lf 7231970428395444469768) (lf 827461) (lf 827461)) (lf 3375385))) (node (node (node (lf 1188989885655097350) (lf 3244381) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 35737416622125) (lf 1144001176435408926) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398220994) (lf 9372063005305799114848) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140753663525040) (lf 1152998479011381260) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1243039680132513816) (lf 107213659177000) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1368215) (lf 9297915701458217795608) (lf 1368215) (lf 1368215)) (node (lf 14430052505) (lf 98416626352154) (lf 14430052505) (lf 14430052505)) (node (lf 16980599003) (lf 8191237171017337569328) (lf 16980599003) (lf 16980599003))) (node (node (lf 10551960982613777399830) (lf 1144021518340046878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100906021045) (lf 8412490009113151242280) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 122057803939920) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926620958785) (lf 8191345268403510935620) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11745419427) (lf 1026930679290298440) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 1144046258291195948) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 8117459179931387346952) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522847))) (node (node (node (lf 221195) (lf 3228009) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 1116987275252531244) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827023) (lf 806241099449761800) (lf 1827023) (lf 1827023)) (node (lf 2056403) (lf 8191147086930162090010) (lf 2056403) (lf 2056403))) (node (node (lf 1261038683667218440) (lf 139651064135806) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622837) (lf 7084306414808068325404) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 1112518862144634928) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 8707854091473201627184) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953313437) (lf 878307491996762156) (lf 12953313437) (lf 12953313437)) (node (lf 9298023808194401632412) (lf 8265006128515753967656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 129754385465452) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956119745) (lf 990900777055387718) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 96768366002312) (lf 1117010368419266646) (lf 96768366002312) (lf 96768366002312)) (node (lf 8412634141899923931268) (lf 9298194940028278063156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843262521384) (lf 9445732839631948070920) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3359035))))) (node (node (node (node (node (lf 155655) (lf 3195197) (lf 155655) (lf 155655)) (node (lf 12550791341) (lf 131956428505155) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768226848834) (lf 9371846811632964010042) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13355992209000642732130) (lf 6936669403027247153164) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988891270258698) (lf 3195245) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132504104607917) (lf 900818891184865332) (lf 132504104607917) (lf 132504104607917)) (node (lf 184724396580942) (lf 891787497708085256) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 7305757414586021543962) (lf 8389599349) (lf 8389599349))) (node (node (lf 1515673) (lf 878307490654584856) (lf 1515673) (lf 1515673)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 1153018270221000752) (lf 8255168603) (lf 8255168603)) (node (lf 141304224768221) (lf 9445732861622180626480) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15100797073) (lf 1035935128222482476) (lf 15100797073) (lf 15100797073)) (node (lf 4362592303) (lf 8265042157312772997160) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088905808) (lf 7231754255613330292744) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 9482770504547611443392) (lf 1062958371093446726) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 138554572243011) (lf 7315365933) (lf 7315365933)) (node (lf 4899528713) (lf 1144046259633373248) (lf 4899528713) (lf 4899528713)) (node (lf 132507057873125) (lf 792710507613519884) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 1117002668415320136) (lf 1532083) (lf 1532083)) (node (lf 7852433477) (lf 882803942651101196) (lf 7852433477) (lf 7852433477)) (node (lf 16443416757) (lf 8707755000186771390490) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983818403986) (lf 878307490923020316) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 7822320292945868685340) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057749) (lf 107757508788275) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 9445624781828193304636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880251703440) (lf 1026927929504596020) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12819226783) (lf 1080989266169593896) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 693629116787933192) (lf 15772459235) (lf 15772459235)) (node (lf 3178765) (lf 1062971565232980062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3293521) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 1026906486611935260) (lf 61027123601455) (lf 61027123601455)) (node (lf 12175328519692063621130) (lf 9372062992111659581512) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291503) (lf 9445615748240659480588) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 945853788618670227) (lf 3408255) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515699) (lf 131956831551590) (lf 1515699) (lf 1515699)) (node (lf 14967038103) (lf 806241100657721370) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 7231970450385677025328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345243) (lf 878304192522305566) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 7379454321087469649950) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 108859637760070) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443547838) (lf 891820483728162884) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1315106070263595048) (lf 963877535526600768) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 12953575601) (lf 8486403088396713525292) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260036) (lf 8707709954294892953608) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162395))) (node (node (node (lf 92919001391241) (lf 3211615) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369121227842879528) (lf 1026913083681701928) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832738445) (lf 1135039062794535012) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 8707863078881247084556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 107214867136570) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1080987066072563736) (lf 3825639449) (lf 3825639449)) (node (lf 16711852233) (lf 882802288551682096) (lf 16711852233) (lf 16711852233)) (node (lf 16846119099) (lf 8117459201921619902512) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579355) (lf 954870334661230632) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 7084360464600666636328) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862871) (lf 16576790608) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304359002305) (lf 999906876798517316) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1144046258425413678) (lf 1630403) (lf 1630403)) (node (lf 6913040425) (lf 990866690986868744) (lf 6913040425) (lf 6913040425)) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 128654538801314) (lf 1144037463741677664) (lf 128654538801314) (lf 128654538801314)) (node (lf 127008023060679) (lf 1135039059975962682) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925347) (lf 8117261023746805940236) (lf 1925347) (lf 1925347))) (node (node (lf 918820095555379332) (lf 3342701) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030800529) (lf 1135006071808557108) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 74772159815688) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 846761399723458586) (lf 8389566565) (lf 8389566565))) (node (node (lf 85231410240267290920763402) (lf 1008913529116033048) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 67624059232283) (lf 9371702679952213475356) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853203) (lf 103366106153020) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 7305793462074738245692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15100780697) (lf 1144021519279570988) (lf 15100780697) (lf 15100780697)) (node (lf 4228341791) (lf 9371846801737359360040) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 8190984947447971807240) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 1062970465587003472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 1144050657881211000) (lf 11879686285) (lf 11879686285)) (node (lf 5436416009) (lf 1080987069293789256) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823917) (lf 846753701128798220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 466997) (lf 1135023663994601556) (lf 466997) (lf 466997)) (node (lf 14832804037) (lf 891811141905858572) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 999883785980477466) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 1008913529384468508) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026797) (lf 8265105201110486532124) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 990899682174271556) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 103361475641404) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368227) (lf 1135014320561684532) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9150620980841263448104) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 1450159) (lf 1144000076923781148) (lf 1450159) (lf 1450159)) (node (lf 1925325) (lf 1144046261109768278) (lf 1925325) (lf 1925325)) (node (lf 13503584176538181550126) (lf 8707754992490189996044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5704491033) (lf 3211649) (lf 5704491033) (lf 5704491033)) (node (lf 2023609) (lf 139654084034686) (lf 2023609) (lf 2023609)) (node (lf 14430150857) (lf 1112496870435356698) (lf 14430150857) (lf 14430150857)) (node (lf 8389615707) (lf 8191201142220318539824) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345229) (lf 963877533244899358) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899516968988) (lf 9371846796239801221150) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298154428528259072156) (lf 1112518863621029958) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841345) (lf 891820485741428804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912532515) (lf 131954483134528) (lf 6912532515) (lf 6912532515)) (node (lf 12953559217) (lf 9371954890327439704108) (lf 12953559217) (lf 12953559217)) (node (lf 1099008066820260036) (lf 882780299124572168) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293467))) (node (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524526761) (lf 837764098355052588) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376005711) (lf 1135043461646352504) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 9445795892225754628108) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 117660831580246) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 1144046256949018648) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 891811144321777712) (lf 15101141145) (lf 15101141145)) (node (lf 68727732019293) (lf 9445624775231123537968) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1826975) (lf 1035935127954047016) (lf 1826975) (lf 1826975)) (node (lf 103915996946589) (lf 8486313014205142695976) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 1112518865097424988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358904001) (lf 990900775847329862) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 335881) (lf 1035944475614822484) (lf 335881) (lf 335881)) (node (lf 55531042054213) (lf 8486403092794760036404) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121000009) (lf 1152996279988125704) (lf 8121000009) (lf 8121000009)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1135032463510175844) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9371846814931498893376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930565189677) (lf 9445426597056309575692) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 11745239175) (lf 3309935) (lf 11745239175) (lf 11745239175)) (node (lf 8855234388183685070992) (lf 1116994971833925690) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 1062947927477813256) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8117450182627737239578) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897410068490) (lf 1116999920173121560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751532957909018) (lf 7084360458003596869660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 1112511166368432188) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 8707746011679214305340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953264273) (lf 900827139535339566) (lf 12953264273) (lf 12953264273)) (node (lf 8523341855) (lf 9298113868637915480104) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 6493947543058389352456) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 122053173428304) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (node (lf 15906218125) (lf 756690508969213980) (lf 15906218125) (lf 15906218125)) (node (lf 13490495625) (lf 8486529204579442917448) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 846753703142064140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675520925874) (lf 1035951069262037088) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 98415686582284) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 8191345245313766752282) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 131954482839580) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 1112511166905303108) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747966) (lf 990895279497248828) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3557138473) (lf 954870335869190202) (lf 3557138473) (lf 3557138473)) (node (lf 70922862534705) (lf 1144046258022760488) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 8707655911099364409352) (lf 7315693637) (lf 7315693637)) (lf 3227925))) (node (node (node (lf 40133852209159) (lf 3490135) (lf 40133852209159) (lf 40133852209159)) (node (lf 1564847) (lf 1026907586123563038) (lf 1564847) (lf 1564847)) (node (lf 1794243) (lf 1117024664016584800) (lf 1794243) (lf 1794243)) (node (lf 16175169712) (lf 999876089399083020) (lf 16175169712) (lf 16175169712))) (node (node (lf 1243039678521868306) (lf 85771571191836) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1564839) (lf 8486258962213521129496) (lf 1564839) (lf 1564839)) (node (lf 16711950551) (lf 1112510064575086618) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 7305793455477668479024) (lf 8255266875) (lf 8255266875))) (node (node (lf 1302559) (lf 131954482855966) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 7084324435803647606824) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 135802974486598) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 1062957271447371844) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 17248559289) (lf 9371981911925203976236) (lf 17248559289) (lf 17248559289)) (node (lf 127008828350631) (lf 882780301137838088) (lf 127008828350631) (lf 127008828350631)) (lf 3408159))) (node (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524493969) (lf 1008900884195442732) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449862223) (lf 806221308240166920) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7305703371390492999706) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 16107724944) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 990890336124108848) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 68727329366109) (lf 96764405874736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 1135014319756378152) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 1080966176425066536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 1112518865231642718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224686273) (lf 1153030364848586822) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 101716705222793) (lf 1144030866671910996) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377215173) (lf 8486529193584326639668) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843396968520) (lf 9445723832432693313544) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 1135033563021803622) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 1080989267780206656) (lf 4899528773) (lf 4899528773)) (node (lf 1639370194860933164) (lf 792710505600253964) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113260302041222) (lf 3424627) (lf 113260302041222) (lf 113260302041222)) (node (lf 434227) (lf 1008916277358231624) (lf 434227) (lf 434227)) (node (lf 6241820755) (lf 806241099718197260) (lf 6241820755) (lf 6241820755)) (node (lf 16980549845) (lf 9445615755937240875034) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073901723) (lf 878294296783290396) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845873339) (lf 1080962877084827676) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 1153024870713393212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 8117459208518689669180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 864778000343957648) (lf 878307492533633076) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 693629114774667272) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 140746079191120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884109) (lf 864776900026302492) (lf 130304812884109) (lf 130304812884109)) (node (lf 876623) (lf 9298194951023394340936) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 8117450174931155845132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 679955) (lf 3441021) (lf 679955) (lf 679955)) (node (lf 516153) (lf 1035953268285292644) (lf 516153) (lf 516153)) (node (lf 12618104422856248573974) (lf 1062947927746248716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8707863086577828479002) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 878294296917508126) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 9150620974244193681436) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928797) (lf 135802840268868) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153061709118619870) (lf 9445732868219250393148) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1315079681447624738) (lf 1116999922454822970) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 11806492703664705601584) (lf 8412526040109193527340) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693637) (lf 7305757404690416893960) (lf 7315693637) (lf 7315693637)) (lf 3408153))) (node (node (node (lf 1188989886728839174) (lf 3277149) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 35737416622121) (lf 810740301567524904) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 9372081019704308629600) (lf 14832738501) (lf 14832738501)) (node (lf 1007733) (lf 8191345237617185357836) (lf 1007733) (lf 1007733))) (node (node (lf 1237015) (lf 94567664214060) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1080958478769815576) (lf 2023591) (lf 2023591)) (node (lf 16711868569) (lf 846773490995847216) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 8707746005082144538672) (lf 16980598971) (lf 16980598971))) (node (node (lf 1288081174635470870) (lf 878296496611885096) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 103916399599773) (lf 8486276985408123666472) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 135804584968272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14167680482238421270592) (lf 8707854102468317904964) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 135255433986214) (lf 8191246156226359771144) (lf 135255433986214) (lf 135255433986214)) (lf 3195173))) (node (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 132503030849681) (lf 1135001673762045996) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412361) (lf 1112485874110955528) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 8707655920994969059354) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 878287699444989976) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 7379454319987958022172) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 98418102747184) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658288700) (lf 990888682427482160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100797085) (lf 900827139401121836) (lf 15100797085) (lf 15100797085)) (node (lf 9298010295745849426076) (lf 8486367057400671240232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 135805524623468) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303419248833) (lf 9445723866517553774662) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101166412513416) (lf 1144031966183538774) (lf 101166412513416) (lf 101166412513416)) (node (lf 8412670170696942895236) (lf 9371981916323250487348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1062924286232985608) (lf 1925227) (lf 1925227)) (lf 3391803))))) (node (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 15772016813) (lf 131956429316192) (lf 15772016813) (lf 15772016813)) (node (lf 98530627489893313900199942) (lf 9371900854828492554298) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 7231817308207136849932) (lf 15906726115) (lf 15906726115))) (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 1008905282241953844) (lf 132503030833297) (lf 132503030833297)) (node (lf 184724396580936) (lf 891811141637423112) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131109) (lf 846761397710192666) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 900827138058944536) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 1080956280014962716) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 1153057306105086000) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768189) (lf 1062946276465541168) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15101075615) (lf 131954482970668) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 1080973873006575656) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 7305541231908302716936) (lf 15101321437) (lf 15101321437)) (node (lf 9482761497348356702400) (lf 9445795924111591833670) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 7315234829) (lf 138554572824700) (lf 7315234829) (lf 7315234829)) (node (lf 5436416069) (lf 1080980472223924296) (lf 5436416069) (lf 5436416069)) (node (lf 139104396091627) (lf 9445525676248111906828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187981) (lf 3375481) (lf 1187981) (lf 1187981)) (node (lf 1466531) (lf 1135017066924834888) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 882782500765073420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040562678857908) (lf 891797395997245466) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952621714) (lf 900827138327379996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 1080973872201269276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 107764152664132) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 990895278289190972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008911880117485712) (lf 1035935128759353396) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 9445426594857286320136) (lf 15772475619) (lf 15772475619)) (node (lf 3195149) (lf 1153043558988365918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 1360121175547961382) (lf 131951865495580) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695949) (lf 9372081006510169096264) (lf 1695949) (lf 1695949)) (node (lf 13503584176538450182222) (lf 891789697402585100) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1946361875) (lf 3441023) (lf 1946361875) (lf 1946361875)) (node (lf 1564857) (lf 1144040758854008934) (lf 1564857) (lf 1564857)) (node (lf 14430036119) (lf 846775146571595802) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 7305757426680649449520) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 878307491057238046) (lf 103914386186381) (lf 103914386186381)) (node (lf 95507501207548606221221916) (lf 8486258965512056012830) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8265136760400524181660) (lf 135802974240838) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2105473) (lf 8117459212916736180292) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 9371846803936382615596) (lf 141300197744817) (lf 141300197744817)) (node (lf 134156258156770) (lf 846751504118808584) (lf 134156258156770) (lf 134156258156770)) (lf 3195163))) (node (node (node (lf 110511187435657) (lf 3277151) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369129474381430828) (lf 131952670801960) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906480269) (lf 1144046262049292388) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 999876090472939532) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 107215269789760) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 1080989265095852056) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 882803945067020336) (lf 14295834777) (lf 14295834777)) (node (lf 9372081034554964132026) (lf 8191246178216592326704) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302679) (lf 963877533915988008) (lf 1302679) (lf 1302679)) (node (lf 106115557073053) (lf 7379508369780556333096) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862815) (lf 140749501890640) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358969585) (lf 9445732872617296904260) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26940786663433) (lf 963886881576763476) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1080966177230372916) (lf 1728707) (lf 1728707)) (node (lf 8121016393) (lf 999873890375827464) (lf 8121016393) (lf 8121016393)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 128655344124076) (lf 1035953271707844708) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486466157489772093634) (lf 1144046259230720058) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056427) (lf 8191048000041778364428) (lf 2056427) (lf 2056427))) (node (node (lf 918828891648401540) (lf 3211631) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 1008908580776837178) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698586323) (lf 98415418146824) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 9445579727140221845530) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590831888008332066826) (lf 1026927927625547800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751533025091634) (lf 1080958479038251036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 103362079621180) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719085) (lf 882808886426894396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953297041) (lf 878300895061114926) (lf 12953297041) (lf 12953297041)) (node (lf 8523341883) (lf 8265096200508301541416) (lf 8523341883) (lf 8523341883)) (node (lf 1843423) (lf 8707493781512778776584) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 120953661784144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 1144052856904466556) (lf 15906250925) (lf 15906250925)) (node (lf 13490512069) (lf 9150593976835685220424) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 8117414146134136815628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (node (lf 499765) (lf 1008923973939626070) (lf 499765) (lf 499765)) (node (lf 16443482325) (lf 891789700019830796) (lf 16443482325) (lf 16443482325)) (node (lf 974935) (lf 1062934181703188506) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 1026927927893983260) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 999906875724562483) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 1153024867290447932) (lf 2089087) (lf 2089087))) (node (node (lf 1859747) (lf 1144021519816441908) (lf 1859747) (lf 1859747)) (node (lf 35738356260913) (lf 9298194933431208296488) (lf 35738356260913) (lf 35738356260913)) (node (lf 827491) (lf 792708306576998408) (lf 827491) (lf 827491)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 11879702695) (lf 774706006990356510) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 1080989269927690336) (lf 1695939) (lf 1695939)) (node (lf 141303419347121) (lf 891789699415851020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5704687641) (lf 3309953) (lf 5704687641) (lf 5704687641)) (node (lf 1564851) (lf 1144052853481914492) (lf 1564851) (lf 1564851)) (node (lf 16711868629) (lf 98416626106394) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 8707709976285125509168) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832607389) (lf 1008913529518686238) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187765) (lf 1080987066475216926) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976408625308) (lf 108859033698355) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808609) (lf 9445624786226239815748) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 1080989266438029356) (lf 141300197728433) (lf 141300197728433)) (node (lf 134156258156740) (lf 8117450172732132589576) (lf 134156258156740) (lf 134156258156740)) (lf 3326235))) (node (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524526737) (lf 864785696119324716) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747535) (lf 1144050660901109880) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1152998479011627020) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 123158389719136) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 6198817663272125448220) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 1112497971423395888) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492573) (lf 990888681219424304) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966841503) (lf 131952670171176) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971885) (lf 1080962877890134056) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 120958292443228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224751857) (lf 999907975236288582) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 31339370061833) (lf 131955624009812) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459212463588810818) (lf 9371846808334429126708) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8120999977) (lf 8191345235418162102280) (lf 8120999977) (lf 8120999977)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 1144039662764933220) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 1080987068756918336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478765) (lf 6936768482219049484300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745353873) (lf 3482023) (lf 11745353873) (lf 11745353873)) (node (lf 8855301943827497320592) (lf 1135009370343440442) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 1112518859460280328) (lf 14698569875) (lf 14698569875)) (node (lf 16712114389) (lf 8191237158922709663770) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 1135014318682636312) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819341499) (lf 7379508363183486566428) (lf 12819341499) (lf 12819341499)) (node (lf 14967070875) (lf 1062952878165819452) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653501) (lf 882808888440160316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100747921) (lf 1116999921649516590) (lf 15100747921) (lf 15100747921)) (node (lf 12953575611) (lf 1080981569588084776) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 6936669400828223897608) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 1153043558988234832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511117) (lf 774704907478728732) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514207752328) (lf 1080989268317077576) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298240007368016167084) (lf 9445579719443640451084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11879456905) (lf 3375485) (lf 11879456905) (lf 11879456905)) (node (lf 1098981675520925874) (lf 131956428898400) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232641470535) (lf 76973800554508) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 8707854079378573721626) (lf 2023639) (lf 2023639))) (node (node (lf 4093878285) (lf 1116999920441557020) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 8486529180390187106332) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 1062957276212330564) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634616894) (lf 9445723861019995635772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6778363945) (lf 963877535123947578) (lf 6778363945) (lf 6778363945)) (node (lf 11806208975238779568176) (lf 9298275998224501112872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 893029) (lf 792708308590264328) (lf 893029) (lf 893029)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 1116979578671136798) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 1135039062526099552) (lf 1925315) (lf 1925315)) (node (lf 140753663525040) (lf 1062926485121794060) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1243039680132481042) (lf 107212853870620) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1564823) (lf 1080956279746527256) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 1112511164086730778) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 882802289357127728) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882915351) (lf 1116999920575774750) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 7379472340983537303592) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 120958292295760) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 107759522152516) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766215) (lf 963880284506996808) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 1117024660526923820) (lf 17248559281) (lf 17248559281)) (node (lf 135255434215622) (lf 9445615746041636225032) (lf 135255434215622) (lf 135255434215622)) (lf 3440927))) (node (node (node (lf 7379454317793767399556) (lf 3539297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132503030849705) (lf 1026915282704957484) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972615) (lf 630578722608611336) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 792718202181648410) (lf 2023603) (lf 2023603))) (node (node (lf 1677910025) (lf 136352529252472) (lf 1677910025) (lf 1677910025)) (node (lf 12416622761) (lf 6346436651858344083484) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 1112510066051481648) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68726792364093) (lf 1153018270220681264) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671595673) (lf 1144021519011135528) (lf 10671595673) (lf 10671595673)) (node (lf 9298023808194401697964) (lf 9297996775047603634216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 122057804071006) (lf 1843297) (lf 1843297)) (node (lf 141303956250849) (lf 8191345269503022563398) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 828759099802173576) (lf 1026938375871692886) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172896167502018) (lf 1080989266974900276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621351947657871400) (lf 8707863076682223829000) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 1144040762276560998) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 1080990367291850816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517228) (lf 8117360102938608271372) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 113261375783046) (lf 3473779) (lf 113261375783046) (lf 113261375783046)) (node (lf 483379) (lf 1026930675867746376) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 1112485874379390988) (lf 5704933445) (lf 5704933445)) (node (lf 16980549813) (lf 891797393983979546) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402579759250) (lf 774704900767711243) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001394393243) (lf 8264979100320919928860) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 1153057306910392380) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8191246184813662093372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008893188419813520) (lf 900827139937992756) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 8117261021547782684680) (lf 7181475939) (lf 7181475939)) (node (lf 3211529) (lf 8707863122861712195676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 1062952877965025420) (lf 900805697045331996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647179) (lf 9371981927318366765128) (lf 647179) (lf 647179)) (node (lf 9298240007367613317292) (lf 8191237151226128269324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 466967) (lf 131956697333860) (lf 466967) (lf 466967)) (node (lf 14967038163) (lf 1112518859728715788) (lf 14967038163) (lf 14967038163)) (node (lf 17249018101) (lf 999883787054333978) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478164998020038606860) (lf 878296495940796446) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311917) (lf 1117024659453181980) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 1153057307447263300) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153061709118619838) (lf 1062952873535307836) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1315106069726691362) (lf 1144021520219095098) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 11806492703664705568816) (lf 8486313016404165951532) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852564549) (lf 846751502105542664) (lf 7852564549) (lf 7852564549)) (lf 3424537))) (node (node (node (lf 9740205152083657170950) (lf 3293533) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35737416605737) (lf 864783497096069160) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480325) (lf 1080990369707769956) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 8707854071681992327180) (lf 958547) (lf 958547))) (node (node (lf 2080579607) (lf 107214061830190) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 8486313005409049673752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239497) (lf 846775148047990832) (lf 15101239497) (lf 15101239497)) (node (lf 17114816747) (lf 882802291370393648) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579287) (lf 878300894658461736) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021021) (lf 1080958479843557416) (lf 139100906021021) (lf 139100906021021)) (node (lf 105784551419033653416149022) (lf 129754385449040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002361) (lf 990899677543759940) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745419399) (lf 131954818703432) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 8412616113201252728878) (lf 680003) (lf 680003)) (node (lf 1108012517094375590) (lf 8707754990291166740488) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227941))) (node (node (node (lf 147336437276682) (lf 3342697) (lf 147336437276682) (lf 147336437276682)) (node (lf 106114751766697) (lf 1144008873016803372) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791076936) (lf 846775145363636232) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 792718204194914330) (lf 1859795) (lf 1859795))) (node (node (lf 1253527) (lf 878294296514854936) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 7822176177757792567324) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 135801498091568) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 9445723854422925869104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10671562897) (lf 954870334929666092) (lf 10671562897) (lf 10671562897)) (node (lf 9298023808193998979228) (lf 1080969474959999016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010313297) (lf 5682227753418909384712) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506747171700960) (lf 8707863110767084290118) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 828759099802173576) (lf 1026943873429831776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 1135039059573309492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 9445795890026731372552) (lf 7449976939) (lf 7449976939)) (lf 3440955))))) (node (node (node (node (node (lf 548871) (lf 3309885) (lf 548871) (lf 548871)) (node (lf 15772115117) (lf 1117015865977405536) (lf 15772115117) (lf 15772115117)) (node (lf 98531217785703672605851654) (lf 1080987068354265146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 7305604284502109274124) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552966797) (lf 3260781) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751733905) (lf 1035926880006225972) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 891787500996575240) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 8117414153830718210074) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6107586587) (lf 882808893070671932) (lf 6107586587) (lf 6107586587)) (node (lf 139105067180253) (lf 9445795912016963928112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537345169) (lf 1116999921515298860) (lf 10537345169) (lf 10537345169)) (node (lf 8523358271) (lf 9150485872852442087464) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 630578719991365640) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162371) (lf 1153030364848832582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59927477723149) (lf 139654084452478) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 7231970430594467725324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1144024266179592264) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 1112496869495832588) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 9445624763136495632410) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 954870333855924252) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 107760126132292) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 999902477678149692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 131954483036212) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 9298185926231953539112) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 6936768480020026228744) (lf 15504007331) (lf 15504007331)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3227987) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1116978479159509020) (lf 11879702695) (lf 11879702695)) (node (lf 1679555) (lf 1144046260975550548) (lf 1679555) (lf 1679555)) (node (lf 13503516619794991923246) (lf 8117459182130410602508) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3556974611) (lf 3473791) (lf 3556974611) (lf 3556974611)) (node (lf 1515687) (lf 136355549151352) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 1112492472388780058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 846773492338098224) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730843) (lf 900827138461597726) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 1080956280149180446) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811344028) (lf 999907980940656710) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841401) (lf 8191246189211708604484) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 17248559295) (lf 8486511174787770613804) (lf 17248559295) (lf 17248559295)) (node (lf 129757741859012) (lf 9445579717244617195528) (lf 129757741859012) (lf 129757741859012)) (lf 3244315))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430824) (lf 1116985076229275688) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695823) (lf 1117024664419237990) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 9445732841830971326476) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 109964250185800) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 1080990364607496216) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 882802291974373424) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 8707755012281399296048) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 1008913530189774888) (lf 14966579351) (lf 14966579351)) (node (lf 139101174472877) (lf 8264952085320225423400) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 1112511168515915868) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358969537) (lf 1062957271581818948) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3288670217) (lf 1008922877850550356) (lf 3288670217) (lf 3288670217)) (node (lf 1859779) (lf 8412580087702768582708) (lf 1859779) (lf 1859779)) (node (lf 8121016361) (lf 1062924286098538504) (lf 8121016361) (lf 8121016361)) (lf 3457327)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 128655344107682) (lf 131956697751652) (lf 128655344107682) (lf 128655344107682)) (node (lf 7896134315035445444742) (lf 1080973874617188416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 8707556834106585333772) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453732493) (lf 3260783) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7084346957107568115856) (lf 1026922979286351930) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916691) (lf 74774777298952) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 7305793443383040573466) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897477251082) (lf 1035935126880305176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665754) (lf 9371720694350722990108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 135802303152188) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 8117450201319434911804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100780689) (lf 878304193596047406) (lf 15100780689) (lf 15100780689)) (node (lf 4228243487) (lf 8412670153098246389800) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 630578722004631560) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 1153042459476590672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107761535877253) (lf 3162443) (lf 107761535877253) (lf 107761535877253)) (node (lf 12684992653) (lf 864774701003046936) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 9298167929425630068808) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 8191201122429109239820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731940489) (lf 3539321) (lf 9731940489) (lf 9731940489)) (node (lf 958517) (lf 1144031962760986710) (lf 958517) (lf 958517)) (node (lf 16443416773) (lf 1112497969007476748) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 84669777969178) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 131951864545291) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1080987066340999196) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 999906881429028932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 8191345264005464424508) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 3557138467) (lf 878307492936286266) (lf 3557138467) (lf 3557138467)) (node (lf 35738222010417) (lf 1117024660258488360) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693667) (lf 8117360100739585015816) (lf 7315693667) (lf 7315693667)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 963857191340261406) (lf 12819243183) (lf 12819243183)) (node (lf 1794255) (lf 1080990369439334496) (lf 1794255) (lf 1794255)) (node (lf 17181843692) (lf 9445624755439914237964) (lf 17181843692) (lf 17181843692))) (node (node (lf 5704687645) (lf 3342721) (lf 5704687645) (lf 5704687645)) (node (lf 1466535) (lf 1080949682676662296) (lf 1466535) (lf 1466535)) (node (lf 14430150809) (lf 135800021450778) (lf 14430150809) (lf 14430150809)) (node (lf 8523833435) (lf 846773494351364144) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730829) (lf 1026927928028200990) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 1144046257351671838) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 108863664537670) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 990899676335702084) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88859811084653856798556166) (lf 1135014321366990912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559293) (lf 1080990365949673516) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030849709) (lf 900814493138354220) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 1144052859924365436) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 6936768489915630878746) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 125357412974692) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 98418102501424) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 999895880608383024) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579355) (lf 131954482937896) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971869) (lf 9297969753449839362088) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 135804450881628) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224751809) (lf 1062958370958999622) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3288670217) (lf 1117009268907638868) (lf 3288670217) (lf 3288670217)) (node (lf 1459221259681833026) (lf 8486511179185817124916) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6778593321) (lf 8707854069482969071624) (lf 6778593321) (lf 6778593321)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 131956831969382) (lf 3288702989) (lf 3288702989)) (node (lf 1646665) (lf 9298167925027583557696) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 7231916387398939181068) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892968607) (lf 3359091) (lf 13892968607) (lf 13892968607)) (node (lf 8855301943827497287824) (lf 900825488254632000) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8043744303020015894674) (lf 98415418392584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 8707745992987516633114) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 1144021517937393688) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 8264952078723155656732) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 1112518862949941308) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 9445615774628938547260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075609) (lf 1135014320159031342) (lf 15101075609) (lf 15101075609)) (node (lf 12953575599) (lf 8486511172588747358248) (lf 12953575599) (lf 12953575599)) (node (lf 2105569) (lf 7231817306008113594376) (lf 2105569) (lf 2105569)) (node (lf 3547567) (lf 129749754937424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 130304812916909) (lf 810733704497758236) (lf 130304812916909) (lf 130304812916909)) (node (lf 647235) (lf 9371972920119112007752) (lf 647235) (lf 647235)) (node (lf 8855504637150434525356) (lf 7305793435686459179020) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 1135030261064368224) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232641372183) (lf 135799081926668) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 990876587799576602) (lf 2039929) (lf 2039929))) (node (node (lf 6241361933) (lf 1135014318951071772) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 9150611967044938924060) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 1112518863486812228) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358985951) (lf 8707863105269526151228) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6778429481) (lf 1026927929907249210) (lf 6778429481) (lf 6778429481)) (node (lf 96718788228421268288241712) (lf 9372062974519473537064) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 958565) (lf 9445525674049088651272) (lf 958565) (lf 958565)) (lf 3326229))) (node (node (node (lf 1188972293469052934) (lf 3195229) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 26941189365801) (lf 1134993977180651550) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 1144046261780856928) (lf 1925339) (lf 1925339)) (node (lf 17181843632) (lf 76973196574732) (lf 17181843632) (lf 17181843632))) (node (node (lf 1243039680132513810) (lf 107212988088350) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 2023615) (lf 9150341748868272947224) (lf 2023615) (lf 2023615)) (node (lf 16711868617) (lf 1062947928685772826) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 8117450194722365145136) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030431771) (lf 1135014319085289502) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399665309) (lf 8264916056523206393896) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364451415) (lf 135804450734160) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889394241) (lf 1153029265336959044) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503532199) (lf 1008916280780783688) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 1135039059036438572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135255434215590) (lf 891787498379329544) (lf 135255434215590) (lf 135255434215590)) (lf 3490079))) (node (node (node (lf 106507) (lf 3211625) (lf 106507) (lf 106507)) (node (lf 106114751783057) (lf 131952939237420) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695943) (lf 1112466082901360648) (lf 1695943) (lf 1695943)) (node (lf 2056419) (lf 8117360110635189665818) (lf 2056419) (lf 2056419))) (node (node (lf 3825410057) (lf 138551552508028) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 6641584557038233780252) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 1062947930162167856) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658419804) (lf 8191345257408394657840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671595665) (lf 878300894926897196) (lf 10671595665) (lf 10671595665)) (node (lf 9298023808194401697948) (lf 7379562412976084877352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051153) (lf 1153057309192093790) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956250817) (lf 8707854103567829532742) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 101166882300070) (lf 131955758227542) (lf 101166882300070) (lf 101166882300070)) (node (lf 7822338331541218279556) (lf 9150620987438333214772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843396739112) (lf 999873891449683976) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 136355549569144) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 1117024661869101120) (lf 5436416071) (lf 5436416071)) (node (lf 13429788191944845590572) (lf 8191147079233580695564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113261375897744) (lf 3506547) (lf 113261375897744) (lf 113261375897744)) (node (lf 417827) (lf 1035937875122503752) (lf 417827) (lf 417827)) (node (lf 6241820741) (lf 846775145632071692) (lf 6241820741) (lf 6241820741)) (node (lf 16443547861) (lf 8117459189826991996954) (lf 16443547861) (lf 16443547861))) (node (node (lf 981871590655615122) (lf 878297595318222876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325083) (lf 1080966175619760156) (lf 12819325083) (lf 12819325083)) (node (lf 53332555817045) (lf 891820490371940420) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104127525053) (lf 8707755018878469062716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880251736216) (lf 954870335466537012) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 8191047997842755108872) (lf 6778806307) (lf 6778806307)) (node (lf 3227913) (lf 999920070938050652) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 954848892573876252) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 1117024662405972040) (lf 876611) (lf 876611)) (node (lf 61030076833839) (lf 8707745985290935238668) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 1117018061578109028) (lf 516119) (lf 516119)) (node (lf 14430134471) (lf 98415686828044) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 1062934181837635610) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361549) (lf 878297595452440606) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311901) (lf 1135039057962696732) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510330736797) (lf 108857020432435) (lf 121510330736797) (lf 121510330736797)) (node (lf 9445881521099733975230) (lf 9445795918614033694780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315106070263562274) (lf 900827140743299136) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 11806492703664571351088) (lf 1080962878158569516) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 130307497681093) (lf 8117414143935113560072) (lf 130307497681093) (lf 130307497681093)) (lf 3490073))) (node (node (node (lf 1188989886728962057) (lf 3342685) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11215908654132681343016) (lf 900812294115098664) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758931085) (lf 9150621013826612281444) (lf 13758931085) (lf 13758931085)) (node (lf 1007699) (lf 990868891218182156) (lf 1007699) (lf 1007699))) (node (node (lf 5838675991) (lf 98965710725172) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 9371846792941266337816) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 846773494955343920) (lf 16711950549) (lf 16711950549)) (node (lf 17114816731) (lf 9445615768031868780592) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302683) (lf 878307491728326696) (lf 1302683) (lf 1302683)) (node (lf 106115557138605) (lf 8264925063722461151272) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 135805524607056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002353) (lf 9445723865418042146884) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503581351) (lf 1117002671837872200) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 9371846805035894243374) (lf 811075) (lf 811075)) (node (lf 8121016421) (lf 891787500392595464) (lf 8121016421) (lf 8121016421)) (lf 3260709))) (node (node (node (lf 147337511018506) (lf 3457387) (lf 147337511018506) (lf 147337511018506)) (node (lf 132503030833321) (lf 1035923581471342638) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 1112492471180820488) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 9445525683944693301274) (lf 1859763) (lf 1859763))) (node (node (lf 12416393353) (lf 878300893584719896) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 8264898035527627112476) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 1153018270220443696) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792886373586534460) (lf 8707863098672456384560) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12953313433) (lf 963877534184423468) (lf 12953313433) (lf 12953313433)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922204) (lf 6493884492663606050824) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9482770506747171569856) (lf 999907976310145094) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 101166882300040) (lf 1035951072684589152) (lf 101166882300040) (lf 101166882300040)) (node (lf 1630279) (lf 1144046258828066868) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 1152996279988371464) (lf 7449960547) (lf 7449960547)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p37657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b47cf4f63a13211ac23690bb1ec5430e0a681a4a12f01fc3d188b10f8604a48384411a1321044235846d0afa425a860c42d201d425e2ba90971f4942f60fc8b84a1331044234846d213215f47c3509988d211b48608f4a984b01fc3d288b30f3a1f560f3805a8b330c640904411a132104485e87d508b6166444c845f08d22c8e2368f7908d211b421e843b1c9a42a47c1489988d21f4e2368f208b33117c234846b08f611b421e843b087210dc8608e4d0b3204dc03e4599826e1e9c45187b30f4622c43e187ad101621243d58867111215d422484451a9a3e0c6a98d4f1aa20f3c0b5856f0ad61cdc25984bd044a187430d86e70a461bac37985ab218602b40548ddf184a2c8c26784af033e1a040a085991d4a02e408684890222034c331838b01ea22640ad88b90fa5309626b86530f092c8e6128b230eca061c27d50c3888e111404d81a30026136426783faa183116c85fc46908da3de23ead0bd08d211b47a547c991221f22070c10f022203843ea815aa17b104485dc575212d42e60158070a16f1c143888680a15b07a47fd50978892111484b50a7843e428e855807e88234264234846b08f611b421e843b0872426c208804908b6117c7be8f751c920894853441188b6117c2088f7d1eea39241128137214542a637a90aca147117c72490a30101104622d845f0aea111c222842d081e42a424c84cd082142d6844885ca1670f1c1e982dca163111c857c2a7054a009a856c137044e01f4855cfc90c3910462238445081e1ad42088e651f3e3e8c09b807d0f5a202c42f85310dce1bd479c83cf0efe1e148558653015a175c04e8677049e1d0a855c44503be194c056809ca153111c222842d081e1ad4208845b08be39947cf8fa32152075c0ef809d015202b46fb8f010ca607bc5c250a99aea15d422290a909f61b04846809b014202a4056823f1bee3c0410f8ff8a15335d42228103211a026c09b80ad030e01f47808b230f56087c291886711121872853c5b5026e422a852c1ef14bd3fe60f78ff8a1471eac850c86711123f0a84cc45d08d611b484c8f62a13f1b0427a509d90ce1fb284cc45d213211a423684c11e95426e235846d1ec542662ba8449088a425284bc4c1212b05ac2b5509388fe10e42965091802a423e23280909fbf11847ef508d82ca05a416e508b81063f2430d508990ce22222b8c45f012115b62b8844f0ad9421e22884570ad540d635883a120691cfe358873e856b0a8417b82b4a10b16242a448399072110a841c8191079420603f907f88fe41f63d6880b108941ee3d3805b209f228c3cf48bfa09e22fa83cc8b3110541de34a86c2861f0a74084830ea0eb0a741875073918222fa361c6af06061b0a838c0b9021941be833807e903322cc40c506da0120fba835cfcb0f4541a603e83ed20cf1eb44058820a0cb2184458883a9027204c40a88bc8ff323043fc45d983ae1762831c6b10ac61cfc16a84c6a0c31abc361505f820201b2817c6af205d4176260856aa0b7129c34050598d3218a439050578d5e0c0c817484fa09e213a801c69d056d1f5616090030fa9415609c8e0aa0a71ac436a873aa0a30a841b182f30d3a0ad281bc6b3206d413e46088a48f271e4c3fd830ca09b18b4393504b902222a645588a8a0931a64392504781f241163ca88ac85730a8415c50438daa1c8a820c2a105e60ad281fc2850cb140f634e87248f2f1e5c409503b876a40c681880f88f7b22ac3de48978d5e1a5c17c86c28f331e6444b8662a0730b1c162873d0cee175a81bc5a10bb140d6370873e8fdf1e643f782c0a067077c2ed50318f7a22ac408502f8d221b0a816c67b05b940ae35082b6a053106464247bf81e20b723cac7950f7d409e15186b10dc21a02159c2a105650ade15082b687130e24812c6cd061b0a7418650239182213a810c6d50e791ed644887b48e57143c08f42b185420ac2393c72b0cce1c9a80fc2eb05ca2d8a80ec6990e52406e33b85c4a0331a6c39445cd8d66076c2d385d68b8f171c33485cca02f0b1416981faa02b307c635874b18d9404e0a59011805a022a807c4c1081d403640f887b8bea1e3e3c7887aa0173fb47f29009910a206e451881aa00f0bec0fe900585a60f5a25dc6ad09753ece0168fb2a00722ac3f9500187c610427ffc02d08be0232463c2fb0602068a3f3c8c7112a1f9a0ffc1d70bb507e60fc82c703fd3ff60ef85a10bad3fee10b8ff980fe3fde1318ff58f4a22cc3f44ff381360274037806d01da0e8c1808fb69fe3108c7eb4fef83de098a3c6c07f0f4e1e3440d83ee9fdb16cc30d4feb8a5e3fa63d48fe79122216a7f2c3d91fc716ec1f74fe183d6016a7efc60908b13f7611986369fb7207c3f0c8670fc10c5e24f853082c30c5c0b0811c9f8f3f1c03fc07700fd3f660f3841d1faf00dc02d4fd5849602727e9c30103ed3f4645c8898904722c44114fcf8ba22f0a7dcc3a70daa3ee27e6c0fb05b93f2e45887c29f93222443387aa9f8f06f47e2c7a70fbb228c3ee4fc38b6a186a7e0c2bd057e0ee27dfc5230d1a1bea438c87310e13ef61c0829d06560c327ddc48709713ee635885650ec21cfa7dbc6b303ae0b727dac3a10dc20c927d9c45f07f13ec61c283bc9f5f077c2ee4be785ca0bac5f34fad83ae175a7d5c4c701ce13ea7d4c08504793e9e62685df189d) (ReplayFast.packedGroup 6 0x1eb603b87aca28301dc8a05145815e4512866c0b308c643327f1c5fd0c911eb61ed807d0f5a202c4108fe2a2931b9c2d586208be717442f9501388b602cc8095147a012186a8a2c4630296450e014808aa277106489d84808f43202c3d05141a27644da89fc45b202544f60a1872aa27720f43d2807ca273107c24051378842120289ac1eb1fe101d62bd848280e701cc0098074a2671a6439151318dea14ba7e8c2c10cc63f443f8512f8a161a02878d0f108de11c47c9512d855a035a3fbc2c1102a1fda3e2c8b30f89440e3059102a2570b7402382510141448628a816f224144a60f7805ea24f1e743d2c8b30f49449678786ed1e2d3ed61518fb4a24727144e8874d1399216e42d88911039448608f801b013543ee87d8e5b0266383287dc12f02763aca873c6f50c3943660f7807f1fea09a25dccbb5173a1d345dc488784a60b72441c1ef14b90c96151839f06491fb621d84390dea439a3d9c2a3064902de30686808103020423884691e560204238846f08d21fb4233808108d202dc05290eb08e21ecc04d8013003643f47c681331d5d1ece040847108de11a43d987ed82d63e4a3d9c0b7010211c42348467014a026c04f823f008a011c875843b08723e5c6b08d631f1a087437a861d1106221c45988910fd2216c297857504a60b7487d8103034502de05b8080887b04d409c8e50816f11c42348e57026a10ec23484711f2e087472b846708de3e4c0b590d71bd201fc3d588670f4e228c3d987a311621f0c3f6847b087a42a47c680b721b1447e2458680816f11bc23884691f26162421e843907560cbc19c80b70172044205bceaf02861cac0cf80b7223b03cc06850e7a1ce187288dc1ef1fe14466360877e8f3f228c3cf8ff08faf21cc3eb5117883a402a836d06d1fd91e362d9878ca22b14b4889c85710791f4e44188b31079020604087d31e311ec645987b0a22308fc7fc510f9fda16cc83650ef91023fb2868c8a30f653546454886e90a31f0c45888168b0f22ac42840e187ce182c22c4081a1a21b9c0408d511ede038437790f11ee6161c2318509029615226a8d0d108da35447bc86f51f05421601e80a30139354604090d10dce118c0a590f11a9b14248424b23807a00a4051806e911316442a4443780620162040d0d101022c8c07043af88561f52070cf6f0dea3daa040d0d101c2020487841e5842200740504081a1de1b9c21e84390a1216242a48543024e050c24c81e51c8a020474e41e588da43bc1d74081810202e43d187a71162228c3e187b303c90ebe21e8e4d01021e8c3d388b111461f0c3d9843d08723a9405c81e582220cc406b40e1a1de116c07081e51ede0ebc72241e5a1de10ec2358e491efa07947a340e188b643bc21d80e11ede39140f28f42875f3d0c21d81e5911201fa070c46d08ce05ac86b8e4d026a11b46ef90ef087a02043d588670fda4364877843d01021e94459879d0f4622c43e187ad10162114233816b21a2153c37383af065e0eb421b80a1006211b422d8f4b01c2109c0f2805a886f10f404087a311621f0c3d6880b108a1eac43387ed0a9e08fc13181e501c311b422d8449087a10e46a68d511e9603842138ea5090a050c21b510d87c200ac21983f8a217007410850f1a1e24426236846b1efd22263d5886711123fb2883c309041d441628a8120a20706b4108491992320604491510187ce1a0287ec13f21fa022a401c8b310052dd65ba832916dd43fe2bc852ea1f30bec1eb50e5a166068a868d0d11e3243e4868846721ca43fc0af812b1d3943fe09380a521d6026c7b5801b002604cc0458e9d21fb112408f50e5a1a243940b590f19eda11cc7b850e5a1a243e423390eb21e2029421e843b08723dbc8728f6b0c3a0eac4408885110e22c445188910f861ecc42d852f0aea06840d1813f01e63a7405c81110652034287cd0d11e32434487790f8a1f70eac13250f99ede11ec72250f7802a048a872d0f121c943d611f8feea1e308747b750e5a1ca43c2879c515024943c623390dd1bad439621d90e50c3a3dba402c891100943be10e821b1c9543b640587aca1c303cc02c50d589561512868d0d108d611b40b58f7ea1a7007404e5071887a10e483848579166215a868c46d1e4211b423590d121aa3dfa868c46d21c2434486982550e4e43b405286591591435623690e108ce163c86a80a50136027c0238045047e10f421d84391aa63e0c6a790b30c3a068c0d08881110622140798127027e22c445988a31d4a1f0c3f487b30172034413283290221434e23390eb21a543b67c2847b1c9d434e8698f82a1d7029486790e98026026a873c8871fce14ba872c88311661fa486c50e38a1215ba870c21504323c7a86fc69b0e45437601e80a30135434686a843b21a2187444188b30fd21d142358467014a026c04f8013047e433c132872707623c7478d858d0afa2ada86dc42b090943660f78268a1af00f4054809aa1ab434423690d388f63932868c46d1f05433e23180a5219b052c04550cb890a09a4864d09d108511ee21d90a2886f11ec21e84370aea15242a38411093241a2863c6b50d6215a2862c173074a0282860c2cf0cfe175a84cc5b903d6403680683ee9ec701f43d187a5116222cc3e1879d021a000c02d441188223d8c84c8049088e111486044119ec6116c20890bb88d6)) (q (ReplayFast.packedGroup 6 0x1bb479684731e4e163c0408049014208fc112807f0f564274131826503da1e8c7e586eb20e241747425071a0e244dc1c5830d201f0ee43fd880e8a0f3ca411281b11e4a141c0a9815f1d0a04c480791818f46020a807c1b11e4a04c4794807722be44e2283c1b11e4a3ca48c08ec7043e01fc79481b11e4a3cac3d191811d8e087c03b85fd0a0e435c6de8ff9047e028403b87a30a0e435c6de87a7209e403a283c47908ee3c9c78c84ff0a0d460603b80ad1e5608948ab85fd21da092c04c809f009211e478c8f2707b613fc41c517f88ee012411f80a0a2fb1404087449b802e082a244c49f07e102ee24d84b5017612228bdc6930b42171207dc0fb1f7545e63d3904f226945de4498646a2733f2c28091390219455e09b8082a2833f2c2808111227300343f851378a02448605c8110a217174420351098cc62004186505d8a2a4172466c13700f9230611280828363230436581b11f563b1c04088cd0b1243c2466c1b108ce2334878cf2708e63caa84cc505212d422e10f807e836323040d886cb82be1b2c742472b88a2082a0d8c593118201fc3d688c103623ca43958f2aa01f012488d8f188e571eac84490ed0a3a01dc2fe861d0c361b9c345908b047e403c395850f0036152422280a0a117224c84e826504c619241c382e70e961b1c1dc906990261bea807ce85047e403c793850510720f6c78c903988ee0124050500f8a1211e42b78d4d01423ed4225910aa01b16cc7864ff38f4a01fa7ddc1f103e60b723c3c4770092026a0d8c1431d0a049c46080830f463f2c0d8846720e2054c86b81271182020c3d581b10f463f2c0a18e8520e2054c7dd8ec70102119c84e8dbd009243d405041b1824e3ca446080830f46050c742807703621b2c86b847908ee3c9c7958f190a0a17f4283c3db0fe106c67dd8ec71e5223040a18e851b7a06c428386cb82a605ac84b859f8a0a3c9a283cf19009211dc88880a08363049c6de81431d0a14746848d0d22be020c3d58077006e1e8c05c83db0f0e1e9c868904f211243b430e88ab10721a2c2cf86cb0a0e3f640d8883701ae21342524fbb84aa1eb27d5c467015a026c0248f2b08e23c62466c50920b923061128f2891730f6480648b7807a3fca459c07720d122c62149098915701dc84548a38d6a3eaa450c4692281227e2349138913b11a489b478d87b21e3244dc21f08f522561ec915690ff1ac481c487988ea403a1f6c3d907d90fc61ec83f087df0f641f74313853a0c4a25cc6ad09711cd63568fba8d771a9c35d46a98d521cd2399c6a90e650c4614e8310822701e4089410b80f2042a088c0790221043e03c810e88070f6c201440787b6101a086c079021910161ed840480fb01dc03e408380ee020a439c81521e1212e23c9120902b11a48844801902a20023ecc8150fb11f0640a87c0906b22ac41a47e591561f92405c8ab1095073e40581ce8f23202c3c84809901620223f1c80b0fc51f3640587cc8f6f202c3db47f591661fd2008c8b300211f6e45987da90a721cc429484d90e621323e7c8730f9d180e44a860290cf22e445b47fb91721fea3e8c8c10fa1218643388cc900f219c4034831914620c23c5c8a30f1521264518878904f228c41347f191621fc23c3c8b10f0d211e45888608cc722843314837913e198a41ac89b0cc520ce44e86628c0721fc301448990921222418c8470911110e41a8442905f20cc22147f59062110a3f9c83708851fc6417844285831fd416047e58fe60b023c4c7f10581073e3f281ce80231e2400847918f2200423c5c78b00211e1e3c38010a21f0f64214910ea2eb00ac1fc45d98d661762810c6b1204140ce3599032a03f0bbc80f4ffd8d663ff20ffc6b303fd43062148fe4882b0f8c20a440d87c6103239dc6b10e751d0e35887428e7b1ac439e449787ca125a1fbc3e107ed1d06358874081870a9c0614faf8d663eba2eec6b30bb9175635985d49f5b1acc7d645d78d66175a2edc6b30bb5104e1f18412881f0f8c20745a987ce16a21fac3e107e90ff61f083fc87f70f841fd43f987c20fe2263c6b5098d19d633a90c0a2e71db482b4fb387c23eca8b8c4990a891eb63d68f191d8e45b60568891809211dc7ea488f8c92157c44788659122219284bc077212d45ae40c879ca29f143c86ac59321a944be286912ea1ab116c86a47c388ea41723d6cec71a1e342c8a58e2b015a1eb401e87c3024e04a4742815f0e56026400a80bf049e093416e80ff03e601aa3e1d14f0f86343c685916aa2bb07cc0f8908d22ba066a3e1c0ad1e52452c3e18e2aa29f02b4794914b1c56050c3e1ce85007a08942da807701061e8c45887c30172422c220824b021a054c04c47ad9e52452c715914f22da1eb28b7c445089e15128b6c1271a1e342c0948e8522d7164c8b447ad9b7a3c3420e914b0f5a38aa8b4c0ad02be1cac0d0801b017e0f0c1e8809922cf093416e489390ce224a8a6c15f2299459622d916187c212ac1fe514fa29638ac8a79160a2c71cbc324509588f214242c49094a2c33ca48a58e2b00ee08942da908b22bf17f4795515da11a02b41e1827105ba011404c515b8b6a18828acc02b08b60f84255843307ed455e112878ca2ab1b6c107515382a606728a8c22500fd453e22d81270b2612ac2a2850f229b04a4742514b8166118c0a5822b011d) (q (ReplayFast.packedGroup 6 0x45ae0f5919322d6016a8fbc42d23dd47d60af80a0a3e7085c03f51f1818e02b437980771f96479c3f851ef9e32105c6de91ed83d647a68f48f2aa3d7085c8f0d1e1223547a601b85af88e217442d751e7818e1bcc0d885fb045a092c106820b0612007404c815302be3a14098810ea3cb04a441851e3842e3f648f0d12700fd477e09b849f116547763ce81758f4a2332063c1b1018e05d48edc465005202bc8ecc2330119475e1f091c187f20fdc8e08458835f0c0c0fb41759c5606bc0ba80c701521b2c3c351d58b7212220bacf1902ea3c3471581af024e020c8e7c7a71036473620d91c49fef3fdc0414175818e00ac6858d0f239a473c054803d005601b4037817501fe474e04c91d184a207da8e6c0a9007a092c8e68098a39f10cc0634d09805634228e6c0a9007a05d40b4816523973eec03551c98e1a1a028e3c4610e2618ca8e2c5b907dd470e24f83ec818f06c40638465027e029430482331ffe468e04680170416083c12991a2a383144c2df91a4a37302cc11c8ffe818f36f40d78127036238ac063822d1d8e079c04187ab213a46e478c8477009246cc8dd51b9835e049c3cf40c79c56031c8dc8f0ca37f44448dd51bd8f0a1e0c36a8742a37702740bb80a0a37306bc0938dbd232e020a8dbc3a10dc21d0a885c471221546d62d085d6a36311142288636818f36f471581af024e06c41f0845d0c12031c8d88ec703ce020c3d5909d08ee012422c91b3041a028408c9194a36708fc13151b1a2da031e6de8e2b035e049c78c80c71d8e1e7e0f3879f0105031e0d88609018e069c125820a818f3c640638dbca35b44bc22c487b8136011416e40c7884607ac01b83db00ee06bc43d81bb1e5611c42e88407104a20b400887a1018e017243dc1af024e1f743d38082835f06c4109887b08ca06bc3c8c029015e02320d7c87b027e3a1405c807902963c940d884650426049c6de8609235a3c3424f81af1e320f8c05284770f0e023422c8017232a083a0d7c41d0f220fb40d7881d235f1ed406b51ad90f6084c8d5c0a51ffd46a63e484428f230f6401b841d0f2220841f651a783de10a402d916b07d94686080806a90f721ec71582130362085c7638609049602b4106820b003a06b404c809d02be0c94222866723413c9e23c856e90f738ac10981270362342c687845d042e3b1c30480ad049608341058309003a06ac04c809d02a605e40b5815f211a0c9423b828f1e4e3a1436d8f2b1e32078c0f985050c7617446de810f0b56108c43d87caa34b12a425786809f9b03fc7e651a38f66199c33b91a18db6172431d519f90424676876807ca337105c82f518f8b72106c8c751999046205a8cbc7a71036464e2dc842907dd463e1f785d1102e208c203479f8f3e1e9a8afc39d0f653eae22e85c10c761a6c1fe4f298b7e1a022d7c05b080e07b6411879a836306c471580a503da16ba308d18f214107b60f686110b5d123e24780c29a1310bc021806c8c233eac3c380811d8d16be794915f1a123c940d88e2b014a18448088f0d07b216bc0b58f2702be3a14282807902a6110c3e490a1817204b40864d099e5206c471580a50c22404478683d90b5e05ac793815f1d0a141403c8153228a118c6de808f042602e42dd822b22be3b1c2218839105e079c3e487e31036070c684810c8c2316bc0b58f2702be3a142828079036238ac05281531e52049c0a591931e4a1f343088fff0426457c85051958dc60c92308cf0d07b2184441c50a1a1421f2a8c9c127027e20c474251918b26152230ac69f0961184624f87c71f96206c42a84890c2214c2309c49f0c2a184c298885b0911463e4288488a31b006c036518b902e14043f85117837a1f74442861aa1e31ecc88150ef8d3e1712874c49921bb10cc1fb50718386035c2d5849907f941b60218026a01b0fdc03684cf081d3fb60d391069a1b082c10681a706121e2c3e381109a13033c1f8492f8192070a418c0b902191eb641184048b5f06c471580a50f0e3c641ed87ad1e4a3ca479585fd0b5e049c878901104263c342dd906d083a36f401490dd088a022a3dbc5fd21dd16be0d88e2b014a1e1c78c83db0f5a3c947948f2b0bfa41c42d790111e1a1bcc3db88310ca624ba48ec10100e520c67948f2b0bfa1eb479281b11c5602943c38f1907b641c42d790111e1a1bcc87747b7836238ac3db88810fe208ac48e47b79fda3ca2379c50109fe3a144258f268b5f41c40d88e2b014a1e1c78c83db1e521eb47928f2b0bfa04fc74280790a0202e441c87f10f9a2204088810d0c3640342fe87871e320f6c3f888810c3616ac30e86f30dd60e2c41c87b7105e3424686845f005a0ff424c830d0ffa1ffc3eb85af01a620d406e8831096a056a838c7ad1e4a06c471580a51e523cac2fe82131ffe3c34838808f011211148745071836238ac09f8e8500f241c23d6c1b11c5602947948f2b0bfa45143d690eb227e36f410c84771e1a445c78c51898b2e06828c3c0b32305461630d9009091143be3f890eea023117c808518384563ffa878c127011e02242248015023e04b4742507187b23ca40d88e2b027e3a14280849f0fe2205c42a84890c2e14c282ec3d50341226e1ea80b50345141e2c6856a8363141c0d881ed82d643c20d8cf2b03623c9409b81b11e4a3ca42838fab1d8e119c86b8dbd1136) (ReplayFast.packedGroup 6 0x4b46024847701394b3e3af83a520414b363a592cb870e0ee2964c38507714b1e1b782b4a58b045c19252c3870a4b063aa82eb0d76412e82583b8a57b10ec95ac83f090143fe27f90fe98ff02cc04741bf837e31fc6d3527da25e1c1c2a14c7f9b7610d40638c7f24fa084c115926d1b0149f66df9165257e36028b2c175113d31fe21a8c7f230e360263fcdbb018e31fc109926c98ff031c21a84ab18fa36ec63f8417256a370c304889f107a20ec3d2882300fa049c6e284030966092c1058021002e06b48b28fab225e49f42a552b5913e20f43d29150837f10d420b80c7256a3b140df8f1b257a461c71452bd919a1e9441e92bc82eb05d441e41bf886a461c0df8e28a57f029c7ff41bf882e031c0df8213045a01fc78f87ab0f4a16d4844883d090210ec30d41bf886a105c06381bf257b3c8495dc46d090106fe0f5883d107e1e943ed904f00fa01fc02d805f044a001478f86090496082c00b91650b5603240df482f87b620ba95cc1371d914ade2bb847ca56b49fc06352b3806e4ab488552b18bea4abe3c7882aa55b208c41d889ca5571cbc62b52a9874e1d0a953c57d08f949ee2c8927aa52304fc94852a583c24232951c7f111021872950c451253f421c2b483a70e794a76056816b0345198633084b8a2d3050c8b4529b8a1249d294cc4570c6d4a5e0a1850f0a894a5625384ad2425343e0a58d0ea527040c07e82dca523058c0ce528f815a4a360af819ca42318f431b86d724214a2e018928988f205ac04d528787aa0692942c3d505314a0e3f8883aa5031f8c445482fa21617f4417527fa26a227c422c7a11089499e9338406a4fb1c1c24b9240a4f71c4c2a15279904e20fa93bd07d00f949d623c856aa4e7210c24052718c3649be7e4807ea4db227c935d07d00fd49a628087f49e4f05ac79352678bc63fc28bbc6a105651fce8bb87f2a4cb0fbc40f88210fc21e84931c1bd24c3001402d525f8db61eca3dbc2190f6d497623291d8a4b73f6c0de5259814e08ac92c417182e2026a92cc24b011a0274225801d0415495e40c83eea47f144c91f52558a2614449205253a1121fca5bdc5d116f549462dd83f0905f209c417524f882e01ca926c431116f11dc0219001116e103a925c04307c610c443c523b805248ea924c1530219491692280d2a48f15242a2869b0dae1a02922c00300b10e8637083a10e79403601e842f08ee4032921c0b10472023228bc5190a2e49062df85c10d0148fe3068458a47b12ac21683f6a47702c4115808ca473209c3e352378b7648ca91ac5850a8548ce2fe861aa44f00f491352318c12475a917c6990b8948b62848fdea45711cc3f851678136459c04e5215a42a020a914c9610bda277a443c251110d459e1d19166a44f02ac7ea522588ee3f7a911c24b042148864008662a43f07ac02f521d8a0a0432455c5fd1155486e2c88542a40f0f648ef51f1808a011c16e51e788ee0f8c7ef51d5a4261162026c04d05b9457625e8496a29b1e9c40d91c49e4b049c03e4ec7a42a01f2715c5790a5506c623281b08b3f00a4057808a836308cc04840c78362031c2cf84651b7b0294119808e9a1f11940598239011d342e83384888d9706b42d4459f9b7a04046de80a9007a167c71580c71a16343c0398f251d8e085c36580990336074c874c2fb03ed3c96054915c9e1b091c1054e85826e01f43d3881b23a91bce36d83248b3f36f40808e2b240e3c342cf8f251b7a02a420b80c70de604dc24f83ed102e20747e58fe70a5a15d40ce815302be42847424f2b82d611e486b459f9b7a04042cf4f198a0a47922cfce2b240e3c342cf8ec71b7a02a420b80c7042e16e41f7882121da020c8a687af8b2606722cfcdbd082e38ac795859f1e4a1ebc78683d90b7210c41f78f19102e11c48f847af9c56031c6de8d0b1a1e04dc795841703621174015842f21d2486c78c80f307b611c48f391f100061ebc069459f9b7a38ac0548417240e3c342dc83ef102e3f2c2c98101018e342c6879169033a3a140a9816b0b3e4792201c4710ba2100a90dc0a9007a01ac0f981f1211a0264138819aa433085c2dc921780fe485683383eea427181c908c6050d0148162309204a41f085c83791cca41b04a403e520b8d420ae2904c1ad0b91481e2198dbca3db1e3c2fc51dda1da20e28b5c6070c0a4692794d12f0d02181c22c4dbda2d636f47158f291e4a47b48ee8f0d24070f6421491dea3bb477478c804908ee40046de8ec7042e06c42e68ff9047e02840af8609042246548f451dd9b7a3b1c8ee911aa3db45b47928f19006e108c8f38f2aa3d30f8422e8458a3cf0f6c06380ad0de601dc23885d1080e20943e291e70fe93ca68f48f1908ee0f8c6de8e2b22d647b476381ef1e52031c0d881f915f604a490152058c6e18ec3898656a3d336f48b591ed1d8e07bc79491e8a4073f7c2878e84a3db031c6858d0f23da164c8fe518f88e2463a8f6cf191b7a3ca48f652018a320c8c09151ff845a18da794c1b108c2031c6858d0f08523c342c990d509561534286850b07ea1c6479451f98a1a143c3d94c25842e30928fbd07b00fd47be304822d041545ae8f784171c5647dc78683d923f236f40638d0b1a1e164c8fe8ec703de085c2dc916b000a3f1a8fec04908ee02b43c3809d049a42341e891fb820606928fcd1df1e49)))) (q (q (ReplayFast.packedGroup 6 0x3da43a08f131ec23d6c393872f0de22b3202ccf5325063c94242883d107e1e94827807d251e03cc02c80371e921e1c0af81291d2d4a3e09381a5251e0f2c74b812f1e253c967a9928327fa4ffc7b0846b0af612047b4883d07aa1e9479281a4a5073d4c6e88f2b1ec250042bd93e91ed23d6c1ea8101034a4a0c86181270f923c4c3d49374a8033d4c6e88f2b1ec211ac23e883d0f8a0404941cf2b1ec200f4941815302be3c6474b5283834609e404c4a9ba50611f2053c22b014d02c654d80b11c7d2a8e127929295372a8c7a993ef015a2a6c48e8dd127fa4ffc7b0846b0af64fa42408f691eb620f41ea90c30f4a2a5c789807f067601f29ffc16b253a11e413c809ea7fb02b47a980f327fa3d8494493ad00623d2402c884526414ff60568f5327de34d469b846b0af612047b4883d07aa040c3d293c100fe084c147538581e6067a551d3fd1ba202d49f78a5f27fa374403984ed154617b42e38a9c81634ff46e893ef005202c49c253fd815a4fbc0f58a5e98231d4460853fb803a173480053f988e2101a9fbc5d50bb619dc88180e105a614543d953f5808640029f9c5a10ba94fbe9f78f52a7e307b402e53ef84ea0a2c69a8d3727de4f9c6e853ef84ea0a2c9688f4908d2108401b84811076208c8858f66a7db03cc2ba81a295170ab454553eb884222744228fd68b5f00dc21185aea7d315dc7a953e7807a07cc0f8908d01314f963788346a1870f2c861415d817e057408f53e385ea0ac29f0c22f029202229efcfe90105223e04d809d02a608fc44753dda5d223329edc477108620ec44988470abe156c0a984b30142105411f85cf0c954f660c7817b0f0d4f5e050818301394f560b584c1014210542b6823f0b9e1cb432553d38aee11ac24144118902104424253d1879e0f2c32b529988924a629e7c02b07f54f3637a85fd21554a9e23691c321064a9a933c83d107620fc40c8823209e499c1f753cb88da120a9e4c31904194966212849b96624d3a053c0a70496126c0468013002e1cac04e449b84961114225849b24b14f1e232823b011d4376014845f21b94f1621383eca78712ac9b953c1815a093c1269293211a068a9dfc46108ae18942a54407806e101a9dec6e70c314eee2df85c1225e150a8b8c12722e14ee604d81a3008a011c85953b7a526068a9dac81f211218629d9c66909614ec67fe83f4a33b14bc8ce885ea75f02949d6c16b0f0d4eae1f1842d10f14ea6835807ca74f1c5431a5307a60e020a93dc5090e6b118493d42e581c61cd2026c2e50d75012e025804ca74b117c1fb53a382de04929d0c50921a94e7e03e939d88d24d429cdd35126ed43e66e8842b1ea50a1e14390f8a73300b41fe5397914613c29cac0350fdd4e4e2388404a723210423f507f84ee082a7e8d07f00f9166e2cd8fd0a71f012423b840e9487290c2f68a32a71b10b41fa538b884e11fa9c4c41709014e1e22d83fca70b00f403753838b723b1a9c0c02b07f94dfe15680830f561f842dc81c2a6fb01f49bdc7a5107a4de62128480a6ef04d49bac22101054dce22d83f4a6e328f451f83eb14852ac654d8aa907d62ac29b7c4630296023a9b6c6870d754dae29c869b0e414da62b29367874e1d029b2c6a705e203743f2536395122a641948a90a6c322846e1533b81724cec0885337a66e38829afc14d06f14d76841847ea6b7109c02c5359845e031a9abc42508563202998c66d05860a8c0a69330a6ab053438b8546a6a707a45d153518f4a20f4240534f8b6610941f7534da58a4b4c0d1534b90a204329a4c3ef268f3f6c0e15345855a07a40e153438d6a4d0635784f4a67f03ac013533d8f1e17da458c3d911614cee3e487a901054ce635182b6a66f085c1108ecca66b03a40135333a25e1c3c2568546a6630f3c38b932f856e0dda996c4ad225d4cae2a88734a65341cc435531d907a227a96fd2df263a372c20d8dd6a63b10a42118f42a5bf109420f842b1b912cc68418480963b4b7c2404b17962e2c741988b30a6374c7498d53278bce2ce2992c7f911694c8e83783eca64311a4240512d825602e4896527388ae11240488017041d318e1328081213a49ca604c5b318c630241988bf4a63f2cfc58d8331163d4c7698e8baf0bde318298ec5f10bd62e8a98dcb85186a17b461f440b898e102c27d531387c64c4a98cc5fd08da1fc298bc14125cd15860a984b30ac14c5610f861ca627012443c531182621404086530f8f4a4b72986c04302024c2e01480af00d94c2609b88cd260f3fa42965305907a20648e15303899a103a2a6c7a70f4a206c41e83ed08fe12642ba85478a8e11242a64323863e0c8c39e530180da01bc0e98fd2a5ff01b403781d31f9918f6014863ca5fb1cbc2af52fb829e08d404750aba156020a97cc3cb052910be015842f116d4036015900ca5ef1bd429850a18a02428297ac23325e7182410752f190b614c2977c80910bd4bb62cb83cf03494bae1f6885b0a594ba683e8482a39702d48e552e78896112418c92e582464b8e010820ea5c300dc20252dfa1060fb296ec13100f94b6e2828830a4870c64091463d88ca490a31ac635089618f296cc1df0bad076601390af03b20b7236cc0dd01f11b5e36b86d908b11cce1c88732a5af106423f52d587c2116c22c52718b6a49c23b0c6d50ec21c82969c3950f65) (q (ReplayFast.packedGroup 6 0x451c1f750c588f243129ccc02d27491b2e22f93988c17182c365533985ee4ce2963c69d258d52662288638a92f52442405495884a16e40948ec6a83b1184a0e5493816a0f2c14c5491a1060fbaa47c0c7291b1094a45d2572575522623a83e32459521e28781430a91521684192baa907182431c5481884a4aeaa3fc4ff0ab951f618c92e3023951ee832855ea8f315e497e54778d42170a43cc3e310f1495e41e85b924ad51d628485890a89342e68588cca71315f4241535ba82212028b8c3ed22e201f2459c3d9116548d621384808ae300b42b8429f853e0a6c0dd4f3b8a1a490279ac03726b5101e2348421080d3cb610c92369e47142491a4f1788da4d748e641618282058207dcf1700da03ec0374f17808200fc7e68fbb00e53b460b18ed0849308a418a824904113b4628a8141023d38d630483150419371e42f90ed119908e611c8f2c9a3b419c8ab42399c6a1e9441e8d1d0472371c20f84251e463c5c8ac924b1e6a4f4c79d4e359da238d468e82391b8e109478b9159119a3cd28efc03d0152417a7a0c5d11171347668e883d25763d0268ec8191a3a471478b4d1d8472371c68e91591e6934763d28d1d1da33cb48ef82391b8e4e242348ed0a7134e2441e881923be08e46e3843308623c5c8e68f22a7134e248efd1df0472371c014803d20bd477e11c80a31b8d34260808d089e7f11d422c4ed188623c8a746c11f1a37113c04d4437901a0ee211cce8d1c6a10dc79f84651a363c5c7688f35093e02940638427278a208440d87a1107e4adc79d93ad25123c8c0098fd904720232768ce8d1c6a10dc79f849b814a08cc9b744379d1a38d468d8f17018e109c21b8f351a6e3cec235849a886f346c78b849f1d1a38d405291df1a363c5c0638427278a208440d87a1107e3b4495b8f3b02d64a2421b819c9da3031c68d8f17278a206c41f8e8d1c6a02940938ed10aee3cec9d6889d1e4551b659891c2a3bf15d468d8f17018e109c7468e35014a51b43c38f2308d2477aa36c5751a363c5c063842702d63cec23591df88fe460e41e88191fc93a3668d8f1708523a323f9c4730fe53a367468f2ca24f449c02f4e8d9a363c5ca36883d10320fbc8c18d1b1e2e51b441e8819278a12643d2807d024e0f6409491df1d1a3cd4287859308c2151295bc46b256d51b668d8f1707b2477c79a848108d611a479d8f23098242528c1c5b31e7d44061f29100a127087c3c64ed1884e4f1440e881b1fce20fc8494d1b9a360294a364d1ba306031c68d8ed10cb210ac5505183a30651b2768c42d28da3ffc0638f2304563b44a39c1e727d551c600281bca8db346c79f8e3522a2031c21587a5107a51b4791848108d63ceca37c049275551b671a80c724da346c1128f3ea8d7446c893908aa8cb0f6c27f846f0fe120be211882ea8c716ac1fa4d1ba8c6346c89a8f22a8c7346c79180c7209e20fc44e523d8a1e050c86a51d784663ffa68dc4771a3534764668e349a37031c2158d1a847308e47684d1ba8c638d4016923d1e6a031ca32845d07c2347468d842d07ee12648b5946b08b2475c27e8f3b272314b42358fe7272151aea318e35024e51a60529010a8cf02b49d65463818e48f479a9465085a519c00988cd0f4a20f4a31546788ba0f8468e8d1b07ee12648b5845909fa4c22a32c45d1a3a346c2bb8f3b246310b49d580132461518e06393ab1e7611ac215847ea8c31824105523d895611749c6923d08ba0f8468e8d1b0b8216fc909912f08ee116291ec50b07c248928cac45b2479046e08d9194a4b7496c1f7545f8086417aa2ec02d09564e92915c4ff2455516e20f910aa8b3108c8855457842e020aa2ac137026a36faa29c4c30ad551463a0903507360de2409c6c710264b32a27c6cd0df55136094812d1cb9512e2a982e4a8931a8c15a54478c2e1be2a22c2f126d9510e34186baa06303741749031259151067e48082a87f0bac341832f0d9a50f61dc881390261be2a1dc797077150e634e82b2a86f04a4754404d8d120132a1ac3a50e8150ce3a594318d8e1aa2a17c6bb0df650b643388a6a8573f140e052c18d064b02a14c7170a911b4636886a8a84f0bd481554258b563b1aa11c0b901ad508617c86970565201640287a8a83f413c02b541d8e3e18e2a0dc8ed004d50660af813f21fa022c00d844501354bfe1d192fea82f09947fa808282db1ce40b6856ea82b1a4c3615413a4d6120a98ec7a52639504641e87a523e5503e1d886f10eb550360d181532141502e2ba856ea813098c1738264a80f3c4c10d8e3ea80b086c09d8082a80710542659000a8031c7434045998a1e051c2cc53ff83ce085c13440bd817a0374086539580664e529fec049004d10de0798436a7df08bc04753e9845e02429f2c42b09014a0e1d893e4a1f311dc0248787081e054c259855c9a6f11e40b590ea820b0bdc15840598ca601647a9928300b2105c9f78d351a6e11dc024840f098a43e40558073020a459a9edc04910864f6c44984410c8943e687c8058a51f02d448e5283883e3d22889c44b041d3c96889852e80b301640538e3e959b11540134059815a0162058c24b0131016602c857501623d4c242883d10761e94423807d024e2b340a9815f02d63a5c7b081310a0a11ac7b38f5b0abe16543978f68959b13ac0cd8f670ef60f2c1e1858d0b26) (ReplayFast.packedGroup 6 0x294867936f0b26052c00a8013042655e46d08505045e370c58ac12b055a1f2c08180fd2a6a221c58a809d09ca45ba3e5c12b017206740d28153075604343e587c7100e43441a580d70dce12642a35549aafa0ffc05283e92a9210d43298aa0aa93194c01e80a5020200a4aa4806aaaff174450b554987fe07fc8a292ab1f421744aa4557d87fe02941f486532afa37d421a8dfb2512174402385db187155f61ff80a5007a3cac08080291f4601ac2e881ff2a930fa42e385b918b9209e2128826aa0f17f4a834827904e388492c846d1c452d662e885f48b33057c2cc44858afa1212413cb59104e4af4aa4554b8dea04cc29755499cba5524024954b1c955526aa4846d1cd155269558e6308f21634aa48e4b26f2210c734889327a9209e5ac92bd104d4ad62359548904f209c731846b1fc7495c2404827a12a12cc2608e4b08d24b8441392b496b32d647f18d892386206c41f92bb1b1d55ee3b19020aaf3057c89e5577820603f44434fe396b236347f1955b1b153f8e2c9847902d64254284856f096613043968d8508d25304421883b1126208c2028031014208fc7f18d8ea6bb4d748e1557586fa080c1bb5535a8920acc34e8546a6bb15dc9ae4b5996b216cc1f485c7015254d2ab9c7d30c4155c61cb83d6aadf529caafc6af09f12d665ac8f2b1cc63974955c57708d6557a5acd2ab047a38c410a83e9055a171c0f485b917764f8c5ac52ab8b2604047958e63015205340ce81a502d20f3c735857b1cd219543a092aaaadb1bd431047d98bfa48aa3c9c6e70a8d1e263c98788817b470c40e8fe70f6a205c7e5849f025a02e42808851226e034c2968531017a0e2c376815b0b021f6443a556b86120442ab4c5fd08e21fc2ab3c21d2acb1bd4951556387361d02ab0cef7299a39daaafd30508f9557640d883f2715556e2359258aa4f11aca935261a4c206eaaacc2ad0375555ea4291c2aa8701e4aa1555582a6043aaa9c04909821052aa8c21d2a9f1bd4aa6c5fd0c39552e2349549806e499aaa3c079299d464e95d883d1032464a933d267113955167cb8f6f07d2171c32981e90b72174462e81ff1745550e2809318aa83054c428553f8bfa54daa9ec81f21121882a9dc5bb24b554e61f485c70ca616cc55e55218b765482a9bc5bb0432451aa9ac653157954ce17a836b056154c62d98620a35f207415680b9235d54be86880d0aa5b11b42348f82a19312048648262aa5717b45635529913e420e84191ccaa4f17f4a664b5f84ba09645af552581ca0b72a91c46924b14af67f285bb0432206c95e9146aa4317f48a345678ace1dfaa8fd51f20720e641d3877eaa3f0e941cb877ea9d311dca74551d884a106c6a2551baa2e10747968f70aa33087487355179e5a37a2a8ac4291bcd544e2148dac85b30b640fb54fd884a53f2a88c41b1a8115ce2b984d50add4a8e2fe92a2a5cf4b9c31047b787b21edaa87d3191075502e2fe883d111a4f2ca058648aa1b02fc092540b8e5a502aa85c5bb1e5a4a040de550988e617f41ec8d9b1e5a541ea66888080131f7400481bca5cf541c13450f7845e0c640a292e724e643dc0485507a0f21fa23fdc7fb0f1154162c8932ca99b01e4a6655038b76086430d5501a0f23cb2a7fc41b0852375aa7ec41b1c8953ee2148d86a9f34cb42a2871d225d4cb62a4932d0a8d53de22784450a9613742a4549b807a526a0b8c04502e153d66f0857b1bb553ce1f1843511cd53c61e5837ca9df112422b8638a2cf011c8b354ed849e027aa75c0ad00921e1c0b29166a9d31acc35a80490829539e0af8120a9cb5394097813b1d6d539674581311e654efe2308635277e18eaa71c49f25d5538621894dc9d833af42bd8ec0a0cf020c83383eca9bb02b408094dca9bf02b412781690131537645b807290a3470c42890a0a9b711b42348dde9bf315dc2be8df8a9b309d49f34d1d9a3a470a935d26b090147fe30491fea66b15942b384f4916f02ac968824f0f0e11dc01e81f3116e0184800840f0cea03b47db48b783e602ac968824f049a1e1c23b83e3007a42bc45b94a7082a1acc2e693349e53118479454d788c218cc22b8542a9331114a4c54d588da11f2a69c47125c1534601b9266a99f11aca66c5050fe1532e20b841b08524c4c6eb54c98a0213fc75554c78c12092c10654c58c12092c9e454c3854e0a8c09154c188321202a5fc419264120163048632868b020c4028344a2bf083c8af820aa9671e94a5954bd87da420c242547d8c1251f2a5dc021023952e622494b788ae18eaa5ac41710f152ce41e93d2a96320f43d29376a95f4ba403e54ad88f205ac04f54ab888a114431d54a98cce19dc2e4487ba11a21eaa53c6b501da0b72149c293052a0bec0fd52098c1248241074d4d88c21c7c0a68d4c821704a4085516388e6458a99ac03d1f76018499a54a58d321722a51c89f08325242a50d4651075527e1f7949da1064adaa4dc0ab013903ee05a80fa90271d2c40953e781524f9a9e6c2272799450603c9140a27301e489c5451a0a65142a1fc755287d4cee094933aa5871a0c96152b388564aca938c22524e1184e220861281770f6c05d50a980ee42a20b6c58f02d950ce18191d09c6b08c471a5419814a50629d2c38728651b461c686d0a6ab16549aa52fb88c64bea8aec51122b944de0969136a28f))) (q (ReplayFast.packedGroup 6 0x29440a83d921ea1f2c867841d0f6e004c944918508ee40043c392d10b9e054c11f91930bfa1fcc8a38f888f6f105c41387cb219e107405283d927c2031c10e87b7009211dc9d790010f0e4b442e78153047e464c2fe87f31f121404099951903ce2204a858fcb001604323f9c0790a0a1fca8c9cf8d228f16ec308c5010c211ede03c8f6b1ee2020428087b6a19f01e473e80a507b237a46f18501219e4f840099289228d433e063821d0dea4a8c0408473275e37923e5c417104e39f405290cf26de118c2c9814b1a6e0064109822f228e031c20e918508ee1e1c9688153040a116427e87caa30b0f647b888731eda541ca8d51479bd254246f250f5817a105c7468827102a5452746c0bd102a3a3472a4f2d88ee435a746ce1b1cae3a3470485fd082e53ec0af91df002a44f42dd8219230a3942746c5fd07b23cb44408c951ca63caca654e7d9d1a506264ac473299902f640a8e7d192a02f48a38e8d21e9451e05e8c951cfa2054a0c90f5a33239d205ece7d014a451c3c38c95102a0f64924801300524a2404c809b08ce43d495a9193017a214467c91c30aa6207c40b908910465334a8b85fd25c23dc295ac0a50b26052c0ce953f020603f46b08d63110d492673e80a5192a205486791930a024f8406381330dea3f9440e83179fce0c5a8a3cc95102a057c8a38e7502be4666a9f8eaea28f054c4288e7d00f205ac0a98c95014a205487a91471f123e342829198a28f164c8a350f587b243d28a3d36f0426052ca9f8f930a0a451a87aceef1de611cc87a519988e61eda8c9ceed2a7e3e3285ad34b07d9325673e80a5102a35746af90b5002600a47468de71d5a464c0a980991f2e32547c58593029655dc0ce5193902a39f485a8e8d1d5a029400992891f2214144288f8b26de164c0a58213228f4d643e5c0b902560ab408687cb0f8e03cca9750b59cfa029485a8787228d325605287871ede4a2464a8f90a28f2054aa28ef0992b33e442891c30aa6325285ac8151cfa433c7c594192a823ab273ec8151caa39f470d4f0788f205ac0504e7daa7e395a67ec14108ae048264ad19929a520562128814962b17f43234831a16a1882413c02923bd20564138815014a20c458a8c9500263a34944914708d64d7467e84410bfa39f477d936f0b26052c7f280b9042608bc40e8ecf0f6a0ab4095911d0f9533f68a3846b07b23c1cab08cfc9e0f3c1c9b7514787b23c0473c8fe50b7617f440b91472a86084c9b78ef6992b2c544189419219e325423592ab07b23bec73b90f58bfa533467ec8171fc932568679419162a20c405283d927c243d467e85fd2326325473c51939e0e55b267eccfb19fa3c04767847902d616349448171295a1bd402388870206420c32a8f090e4e15f462a50f5a19e3bdc77d956d0bfa3c1e109900a962b4af4418c8311e0a3c1c77f90f500263a3473d8505162a3be48c1c57719f3470c42d90e4962b33dc67c80a526de164c0a58213045e2c5476650f5a832433c73d8ef90aee3e8c41e94d49fb3054c3c34fa390ae4392783ccf719f2029423c816b1a6e16349448171295a3be4009804704a64f849498ecd21063c1c32a87270afa1bc462a4c638966054ca3f4831814a20c4009928918c63a3423580a5090220f4421883f0f8a206484e904f278a12647d191c31d6a079c7ec85050172017c7bb80cb24921e1a7d1c0a526de164c0a5916f042643d404e4e8d80260054052815f027e3a32631d1931f4520c6631846b090220f440c91c308d61204421909d107a1f148679419014a3ad428292b51eee1e1c9688153047e20c404482131fdd20c60938830a1c3094c949908298c7460c63195571f45318e05293e102d64ebc2c69289295a55b4a968031047e084c2408c63107e0eac8705183a19e3e847ce92bb275e20fc7bb904f1fb143860d1904f21c14396280849f025a14b2841c59721c932663e9847c992b550c40b91c2902b209c40a8c95014a54e264acdb31e0a3cac01491451dfe477c77c8577086253548418ee6902b0294a9a8c95102a3264236846b29b64ebc6fb4815814a3cac01491452832477c21893e1102a460ca9f8f78902b20547ba95811d41325605295371bba4ebc3c38df502a6057c64a8da110a237baa9bcf2b005245148ef84311efa4aac7bb5535814a11a4aa49535193354dc00992892aca560ca9b801900260054052936f08c6164c0a5957904263264227916f0a92126437383ed103e4224a984c99814a4dbc11782130296118c875809d02d20944102845909fa54fc2c98c97193237146d19293055a1f2aab2d53f1bed54de05283d92832433c9f095372ada5594ac1d2ab2b0955966e08df71b3e37b410e9564aadb0294046844527c250640b5858d25120074ac15537842656147f285bb2a6e207c2fe90892ada3712ab2c0790a025592ac2d53f1be1560e0468449089615bc10786e122bd54ee35a86b10ad954d61ff80a5007a3cac0808029228a506403581e30ca607fc9f095352a76460e8c192b6aafb0874ab6553baa7654fc75b553b88d201e428287b70a0a11a42dc8f331fca0864a9d881f102e206c002800b21121f847e58823107e101431081c308fa154c1988112aa6b54d4a9f957cab03140403c87b72afb3ce47f285bb04321bd4a9e553587d23e7c2d985d10b8e317264acc951926) (q (ReplayFast.packedGroup 6 0x2acac88fa1238a208440d90ed107e020ca6a81270ce615d4acc40b7820200f4a6f80ab2a2602dc109872b244e092c01080170356114404c957900d608340b281f32b5902de2c9951302025384085803d29be3cac74680ab244e092c222844f08a202648c0958502ca02dc0d2854103e2526c327829683e300f405580990202537c0f981f127ce529c9a040b788a25614222859307a20f540bc95b5278212b4253866f0db640b40d580b69f4334747d048278496522a339c1372b410a3e6bc8d7b05b9042e01e8e8d015604044138213021656dc1e595130336092c3048099052a0a3cac2815329b2333c4288d568217040405595b90796066c1f48f2b007a537c08095b90796544c413821329c221cc74680ab049618248f7820d01320a54147958503560c240a981f329b2529c33286730d5e12c427a857508fa20f43e288190216470c66955bb82be02c2413d5b9079608dc413419b82be066a413ce8d0156092c8f7828f034e078c41355b9820256de01e94df0156092c304822d23de0264ac2820d002e05940af87b30cde472aadac59307a205e4817854509ea142c263489b8202165c44d55b387aa16540d253bf8f4a206403e83ef07da049c9df55b18b221c4c3c04097889e025c09255af91261912ac4c2370c9a5622085c0b902151cae913824b0e5556b681687b2a24f1c7c89355aba29a020aa00c22511551c2e3859400aadf08a4105502d8cde40b29e0c44f088a45bc86f85489d1b00f4a6f841707d202aca6e951102024a3c0f981f11d1a164c9e080992ade4f9a9e0c271034655bc9e04e8da51e07c40f98101007a537c05580b1211a529c74646118b721842ad4cc3f1872179c5c255a7826a04a46ca55919a3a3e2a98bd3172b2218da9f6d1c3103a3f9c3da849f10a202e4872815327da034aad2c3ef07da4efe2d58499277d568e0d39558a5af11a496b41d983b2077416e40518376000c02880d0a84b118431a94ef284a1522ad0c1351e6156463049590a2ab45548af4df39bf237b42bd8df2ab3f1f6c0dd559d845a18e2acdc13b27be565aaccc3cb0349565e37890fea74f08dc9d3559584fe09d4105559383560842a12c1272849564618c86390e364822ac7c71f08c218eaac6c71f277d433e15090ceab17092c81c5589879a0a527ddc3e9015a225420b824b25a2562401e94df01320594a888101251e3eec35a86650ce61abc27b84f90b2612c2ac4c0ad04964b4444a94ff884a53faa88c4252a21561e214841b1bc1526e1ea80ad007a02640b2815f2936114496894df051e08a48d0801704220c9433786772b0e17540f05587ab0a0b747e6806b002e1b041088307064a199c15c419b8282066a970c82325c1561615182a50421560e09d812f1d5156061258294aaef1bbcaa6556d9a821074646529d815a52b4127858d02d654ec944804708f24a4c43d83d1253955ae58a95659126558642192baaa9345b47bc5545815a550612594acaa7f15ec23e553182c61f0a937d26f2a6154f61bc900306e554e6376954caa6f0ab40e1553588522252a97c01d002e01b2a96cfe70a61546e0218412aa2f0d6410755158dce5332a89c593020202d4861518ba316470aa85cb210eaa2cf2a84c0b92ad5541e2fe8618aa0304d406354fb89fe14aaa66c5932309532e220852aa91708a414754198dde2b229cec5fd27394f362dd953d1fc94e76377813521554dee09a8082a6bb1abc3588782a6b349bc310510582c6050418c910481cb069407281a0a69717f488752f789322c7295ac13b2799496e954819ea2e31e9440c9170a46f150c82dc4ad20b546062a185490932049c83351278a1e051c2a45111893e37c205bc211220602da632c46d24d51f2e0948c9523011e360f3912723e51a2611f8ffa817b02f43e586891de2089463287cb0d123bc405e847700921e3420b951310f2435c777815302be430684c8e7498cb1f2c3448ef1017a089405e87cb0d123bc495a8ee095cb165c3c0468995ca02f484587a710361f2c34490c118c93eb624f84ff25ed319684587ab2112087c91b8de895cb02f410b80bd0f961a245728de72222012481c8f0702a6057c7c890991d5931860a1850f29cd2b9605e925b043e1a243e58ae4983704dc37690aa97eb141499d4bcd9d5242647c44ae5a9fe1e32497c46f2999222e0f785ae8d1302f43e58f2b0152222c218878702a6057c497821f02d204040398477007a40040eb807b07d2171c0fb82df06060bec17a86531f5a19dc3a185b318ca318460d8bf5179a1d3c1c386890d7608f44578327287524be7c88ead042e4262445c7cb24b6194c05e821f02020fa42e385b315ca24bc9519233110a222c40d90ed07e2032c041492f8b66087c1f7881f10421f84876808303d224ba95ac5b3242f106c90b52a388363dc2281c6010a061fc292dd5450f9710943e552498d32172a8ccc6a9265215fa58ac46d1629464e0948e728f9702f43e5889529163c128c2c14d0a8d451ea0892baa1eb00c478350cf85e60b72746c6650ce61abc25884f6904f16e492d481588d64d6a3f9d37b00fd1f2e90c80bc8f6f4e7403f40bd9d1a02f420b8815104e544c05e84171d1a209c73e80a5102a1edc7568d9b1d5e10742fe8e9d009211dc9d7900125a23aac2e7823f08e6191ca80888c8f6f02f420b8e8d104e) (ReplayFast.packedGroup 6 0x24c69a80bd015a09f4093807d0f4a20f43d18fcb27160dcc147815302d63c646b8428f812634d405e80ad059e0b3416182d10f0e572c1474373854e335c0af957921e615dc6b4427d85460a9c13e95cf19ad09f60498d3514b632ec21382a30542572403f87a710360fbc13e8d15079608a41b9427d854204bc51b8a39146a06dc13e8a3294b7296c0538cf699d70a8c15082352bad296e04995b91a6921e622f813f2285024eaec887907c20a941539085004e00c40248d49012633ac2158a5a99d756fc9368c8494b756fc8fb926d14b531e60f48c7894b756cc675409387c20a94153802714b6024cae84a5b8586421416781f505424bd46398c9b03ce296c15695bd193d352643c83e1054a0a9c01380490062421416782c30542324c6a48cf7084207d40f3805b0f3a1e948f98cbb014a404452d8149055a3452aecc87907c20a941538027009255dc6a495d9042649b40538cbaabb321e4abb83e1054a0a9c01380491a9202b47ff8cbb2b9249b2aebc3cb06e501460028050abab10ac7f055d3847e5746304958490f300ac016887918e6324cabb8c790c12570cac24d4785460a9c0af8141023921e6015802d059e0b0c15282a3054221e46a38e8d25e656f40fa8c9b193e079c1568a5b16da2d843168b6f065e0ccc5b1818d15ed57361568b50a7830a8c15393c09a8f56fc6a353a982524ea48f24d47802601fc3d2883d2aee10acae6926d19d63fe4240823f08d63c1c6a355cf82be0472ae6c01308ee10b433a900090f30b3c16682c305a221e467b828f22da572e9598d48ab930a9415182130496082243cc02d197647cc3d2883d0f5642740f38217002622741318d49047e40e4216815302be21e484c8cd6ab8f12ac2a155c58bfa49c2ae1c23f2159570645386ba8a9b3b1c03f81270a9956fe10992f2ab7b08c4979c2a505464bcaadcc255017956de11980bcab6b079c64b4b13855a2c4aad9c1e719094bd615282a325e92f9619c832f17c956be11295ad885649aa43ccd4910f235c2879c2a3054e335c8798d70ab4300a4836559990764f2a5ddc60f0cfe19b415082ad044616ec2e58bbaab231ca437a8a8a9a3f1e9c40d8425238932068148c810842347a814c427205155de1528e8caa8710ac7e854e1883e3212836c2a5054e0f8c8365085807a421251cc2a3054228e451b83291475423e11d908ea3b3119401491d8a9bb046c81c54d98002001c98c54c7884e2252a62c26d207152961139576a937005409253bd88b612ac79193bd26e5522e2d285d6a90b1a8434054598f4a20f49f2542baa8620eaa00c22518c94fe6ad7882aa7e348cc9f3d0892ac135ae6b587a6a4eb14540b792749e6b20f441f87a51032413c03e93c501963cd294ac5910e261184a6b92950c65449e2309126a79320f49c553bd8b564ef29cfc6d70d014d1e25585910c9a1c4c39a94d71e77142c79d53218f46208c958c03728b148b605c8011034e3a328efc137273d45e630491e8a1a711e491650b186324f24104845121a542be11b94c4905f00dc238882e9a7b07ac2d74d338dda541a697c5d1084607ac2da92b127f12b0e211803703d64fc48854abb844a0f468bc807e816f1a7415c40ab816e0f4405588b71a7502ae05588b7805610cc8ef40ab87a202dc05588b71a6502ae1e880b729d2348435886710cca1acc05585c90ba22aec5628ac30b6a1cbc02c864d1a790f4605b803d1a5e0f448428d389a5f02dc01e80ab07a2421469788911a3d34be01e8d2f210b0f8401590ae9a5f0a8405b803d015634bc6518029215e42c4226808d210a08d41378d07055a269a697c0b71a4a4c8445b8d2ea6430f6c05b932119924d049a38d2aa783057c04d844f02494d1e2bb847127b94d061518c60a6430a8c99092271a694c862fe82250f954a962da8abca44f08b4a63487d825e4dd23f1c5f50fc621f21e8d4e1007a537c05592270496114404c93e702be526c8d080171d1a0844ab7864f0f660a5c33b83d10baa4a9296dc153213121a63e68868a39720f495d4fe58e5e157a7d0d0991d393d06990927922152d6620f8b589cd3107c9cf4e0f92ee06dc4c04d5f8cf21c8a65ec5b52801070615681c0913704d4156942b01051cae424883e816f029c05b463d884a106c7b7417188f205c205bc72b016e18f420b94dd1abd18f605b8f2b1cca18f4734803d01563f9440b8fcb0496027404c845102a6057c708850501720434089812b061238cc114820c8e571cac05b94e129f91cae44d94e1020200f4055824b0132059491384512b0a16eca6f80b72a42084c395801700d6472c0f18f41195d226e795863d016e02ac72a8cbb197a398c23691c5102e206c7e5883f29aa54fc95b85751cd6397444d810122d256cc0a98e0f024e4b6a78bd4851fc922de23c92268c7b18f405b8f17116e330465f824b27cd22de78b80b70c7a22dca7e81e304961824ac293e71ae632ba78bc0ab007a468400b8e8d849647ba6bdc3e7088e115431c94a50c6d157e3e288630abd35ce2dc8f409ad7206c1f847df8f6a1f7a6afce5708323932337c46d08d639920f9c10500e507c68e285b9268d042e0948e86816f042c01e94df1e563a3444a80ab29c2040405b81f10426092c3958099002e0a940b291cb1abe35ec6a58d731ad615dc78b41f1816e04040858e8d112a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c406b8153066206740a48238a7ab105c9038e24a49b106492653a79c4a4e7e90384251de94d862568f22a67b088411c52e187c2116c96a85430b464e7a947c021024949369258eeaa48f04cc8d7d1c3093e46ba912c04f03f219640f58b8483e30ab40f8426b84d650ca37fc2f528711bf60e9953c8cb71bf432d86fea3f70a8417a82dc877f0e2c81243bb877e0aec1dd51ad8eca577a80ac74f175d3cde79b90152bae308a8b2c4652bf1453e99e882aa14b01247834f6383ce3f5a788c5971e213cde39695d8982f1d3c60b488988c22222798c2e925913c6651c924c9af70f846bd492f87b624ba789c23128f93b36a748f189d130e04a1f40bb89fe02ea43cc0af10f133ae0a48cea9c6319349d34d5d81263572447c473111d370e23a93d49a1b01e46864d1780f23d8a68ac47327b5224622b9246807f00fc06347ad8f5a1e8a339c1e723e63f1c3d38005283d00fe4488f130ce638c468a8f311a2e10bc2bb84ff08d600fc73e80a51d121e1c0a990a10f8a10b443190f88ce73b346e18d151e62345c21786731d123cdc96e508382be562a339cecd1b8634547988d17085e224478986731e7b01f479bc7a5107a3c7e21592b69d9b34547988d17085e15dc235803f11223c4c68993dd1c61344e22f8d129a2f00fc448946f1e25345601f88911e263454956842e9a2b2244789845b007e34547188d171f96164c25592971d1214148f281530f0e40e4056823f215a3b3268bcd151c621e8c4488f1308b6164c25592972149345601f88911e2600b48ca403f9e7a00fc0558ecc807f3c7c20f88911e263cf48ac8f311e6e38c422f843308d20954240883d0f8a345c68a80af29d604049858aa11d1201cc0ea803f0cb242840a990829e7b3c7c6e188911e263cdc7189473230e3b3279bcf1f1e6e45947984f379e6e3c7c9b0889122b23c4a79bc8911e2619cc0948e888ce7049c8a7867291233cf405e80ad112255042174891851e370c05e8427015a3cdc79892b729a2224279bc5931e6d22464488f1e9e6f0a3c6e1842708da4ff47188f3708fe20f43d280bd1a2e34548b490a5a41a3a2279bc28f1b8602f49fe8e31015a345c68a857522d23a2428293a91e6e054c3c38f1e9fe3492c2174f398aa610ba79bd143018d3cbe210846f0a0a48349d487a30aa64b8278ec5b514e93c461e991fa9d970f6cab44e2f815639ba572c3d515c910be2178f389a2702a4806442f9a2610bc0558eca8f6f1094063472b88321eda217c42f0e5638bc0638d11a822227a217cd131a223c74a478f11015210ba395cd130052028c395925d1e6d1cae68980a30c1e0a3c7888d11085e3c740638f3901563b2c0f4889f0b6a1cac5ac4dc1882e4a3a689d0a52c0e3704063842b2bfa3cbc7f895fb107e413cb028f3708c23704afe807f0426344c68891f32c163b2c7eb86091d1a3c7431d8025035a11dc38c91ac9fe357ec41f904f107a20646e096051e6e344c68885ab07de3c441f085c10b7e44bcb058ff1244a3c72b05c1eb1b815826326871329de2222b02d0a52c0a581e0528e2e9e5f233479756059b82031cb01c42b06e558062139206abff1e9441e9480a14b370406390a51d963ce495988911e3957f63d2883d2bf7031c95d8f38abf308cc304808d08b2005c08d820ea14b429478880c7291a3ce2afbd1550c7542966e095f71e3a10b40638dc104aa07e421590a4abef51cc06355f58bfa494c91955f389924e3a98ac5fd262957c62288632abdf12a41fb55ed8426520aaf5c5fd183544a62149128abd318a491754d188d21074a6855e7805610cc036518d802a4632af2c49f026e4c1aaf1c3eb14e13fae09b8feb22ad57862e885fd08e2191aaefc3a50e79577620d8d1cabb70e5c1d181a2abb34054aec95d78e9e575aaecc7471841575e3aa8c6eaa7b0e8ca534c178e8e1d3460b427184e20becab8439d858a0f041ce953cab9f12c4ae5c66925b135ae6b58082a33f467c1f855c384ea4742adfc3c90349522e0ef948aab6b029489f48898e262222ad9d1770c6555862bb84ff0a5a3f9c42093d2a9d704fc2cf54958b561b2a7d6c1391f594ff605380bca7df44bc39a53c18086168480051c187c2004c8e04f3f8a2a0f8c79f53ab87b201dc28087f10f464b729c1c0b926214c0e0a493eea5f7058c89e52ada756004c8ca416f82de15ba2d3c309226d076e0ed85a70bb9499e05790109c07085c1108ec2891f38b40968e02822b138c98140e981d204542475143806e11a42139266a1e702741d1809a9e3311dca754d79825e086c0414d7181664bea075c49301d6030a63fc22b18fd35a695684069a93024c1b9c22524e210ec935427d809211dc8004093812609f41b98d4925ea5744ae18ca29a9355dc672437384fa55dc1b94cfb8a2a0a8c15393a299771c7c8c2437386e609f40498cba99af08fc7834cbba5ea4d5c97995d1042608fc65d8c731936079c1318cbf19874274ab04cbba4d611b467d95b51ff531e60f58c78992705249e34a63855a2db252dc1e71ff528e615282a707c64ff21b9c27d01260dcc00980a927824bd433f866d0b9228e464d9495198528e616782c303ee02a42dc81e914c528de68f91f286e70b3c16181f7007a02a48d042d1826a4e0a13ec0931a6a09f4649828f815602f213ec27d08da35e213eca5b1976) (ReplayFast.packedGroup 6 0x6fc21780c11e7a3b143c3815302be406a0dfc58d113203049d68ec51e7a3b0c6d380c70842338466e862303ba06fc448845b1c2a3b2409b88a083bb4a24a5681dd08f205ac9d6830503fa21ecaed83a50bb615b426d95a8860b231c18295a9206e4c6a182c2ff060a068a311c89901824eb47628f3d1d864a2423c8ce119ba28c40df865300260fe431191c09463117432948999e563b3c70a80c1146200f408095e700e63b0c20b8431018e02f47628ff121ee226282fc101086601ca518ca3120be10c4762505fa0be3b0c05e8a31082e031c217846b239a206c41f953f0472165c44ccecf1132385282fc433146300f40608a310056417a518d3e31462031a80dce6f0a0a4ea2518cec31d9e38540608101084a2a0c80d8a30a1ef164c7644ecf9d9e22dc7614ecf9e5610bc06391451d9200a476792aaa1cb0404021843126153b3e06084170832517c76247ad9d962202060cecf0f5a0304764817501823b2406390e527a610ba872cecf018e492c44f8ec49d9f03047648da7014a385406390e500fa1e9441e8ecf1d8643dca378f1f085d43de0528e15018e369c87288a11d893b3e0528e15018e369c872807d0f4a20f421392bb1d9d43960528e1501824ae27e8c6ed21fd2cc624f8b309123117c21681be8f5b028c70a40e1805a118c8b040c18182029470a40c18152369c03d8ce119ba031c0608ec31e7a02f487b84271d8a11dc8728e6f26a24832060d15908b6031c6708cdd1b4e3f4428484790b12425496a80c101d61eb422d92ad037d03062c4850908f2050c97d80c101c222423d6c4ab0f5a4dca7e8ce15085e3f4491e84ab1cde141479793a91d8a054c216827d20723ff49b94fd19c2a10ac217846b1fa204a491e8e6ea1ef11b4767501b819a03244594ff19fe215dc795842e9fe304dc7e8846908d63fc4762501788423f4244cc41f1132477c764489991324564761489987fe226420c92071d92118480b81291cde143c8b8883d2981405e03b83ff113244ea79ec0c71b4e22746d394d1018d3c26034830104ea07f2781c1d1004d3bf636e873a9deb11d49184eeb893e4c2276fc12d27d93b1e38985469663109c59893c48fd71fa43f587db209e498273fc609041938960f481eb1b5d36f62808079105d36de333901a9a0b19f433b851a852f405c14b4d0385a60b140fa4d01845e082a67fc3e124aa4752434d25525311f1e23487c688231e9441e84109067057c86b4603a1da4b72251d3192b3110163d2920c82c7058c76f88b70809110ea5988cc880b36dc77a842b1a0a34040b18edf08863bf477a8593080a12ac9b9845b07ee00543d68f030c06389491e8e7f0252128c6db8fd11e5e3bac13e938f08ee168425f8833225e4b82419c5c124491eb6255845b0a1211e4791915d0d324b82301c4431dfa10140b1945d1dbd110e2028db71dea128c22186031dd610843d68f030aee20cc73e8e24906704dc7e847ad9b6e180c77580371dea108420284a30886163473e92751c4a12cc09b87ad00f9180e2028ef50946110c3018f030f43163428a95308c0736dc77a84050946110c0b18edf09fe15dc301939909323c7c41e88570f4214b2301cef50aee36dc712859d826e550a251c46908d63bac9898f028887110c73f8ef5080a36dc0b18edf09463c0c9898eeb0b3a51a4712459d825a2282251cef50aee110c73f812d080a36dc2518eeb084228f47e880a51c49128e2bb812d080a36dc9c784b30945110e73f812d1dea10146db84431dd64c4c9c78f03096611ac2bb84a3893a054c3c380a51e7a389224ed0a110d251fa221ce7f1dea36dc0968443014a1272221cef51b6e10840968405088612764508e248887058c76f9399029212bc11c82b9055a2a0a202cdb702c63b7c2168eeb24fe3bd20b1c1631dfa02f423084051c4a052c6de44059dea058c77e84431b6e02f423084270b261014227917123963c22202cef5088636dc03b81631dfa101478180bd0c1e109c1ec8d0319fe340468290e51cfe04a4282920d1d8e22cc3d187a5093a128c7e594cf107a44842ce86d31066520430150e588c2164c2879579252e008c06084ad23a9101605e84611dea109c2c9850908f2425469b90e5096638947759171006e11a44128404a1cb0f8c26084590c0e4a7a801c2f52005110e0b18efd088639fc0a180a902be1ebe08087ae8f8f01dc89d44439dea10947958f030a0a3bd423581631dfa02f405c91451c4a04a403b83d921ca054c90e90990f8e1f24109881b08860fbc2fd85ab2b1e4cf2872c0a90b2604048a28e25033a053411c8851a29a4dd20b1cef502c63c0c2bb8851248a4e7c71290e508324c3477550e590a2058c781939f1c4a13fc24f93d525d521460b18f03093e36dc77a846b0aee55749e247a1827243da0b1d3a71dea058c213924d1b6d058e872857502c61e846db416390a202bc0808127025a06740b18e7ea1cb470c40e8fe721ca39f473f4851a5223bd492693a7015e00a42c68101231a214473f816321f94a469d380af082e16340809290a7ab02bc0148127027202241178238a48b4f5492284ff082e127c97585771de91e863d09245825a04e473f90f7a1ee08e23d0c0a5238620843d0881d0f6a127c92280f30b1a4a4642892911cfd21468e1881d1fce1ed440b8fcb093e140405c88512242)) (q (ReplayFast.packedGroup 6 0x2d455f827f0b8a3c72560cd61158232fc2158d489583029c1a14abf9ac2024c1a180b5157e32fc8a295a119d635b46a78d190dea417c69c841927992afe6e08d4886870d0c16782c303ed28c61d88264868728c40f48343146328c46774343868628c604986558c1e194a1a1c6531ac2195433a92f52b7a574497980c7047e18b43158abf04c22b041a18417146209f43bb8b7b1a810d0e3f48819068642148e28d2486871fa43d28cb3191a020c1a187ea95832dfc5d38bad0eee177c5da4abf85460a845ba8ab185460a84197833916c1195632a860f0126359467782cd05860a8c15095bd25e60f5c063862d07622d8c5b8833116fd2ab647c8aab8e9e23d2552d3571a912a560498cee952712c42054a8f994610948054a71815629c2546c5e5142129d60f48b8e94e30a3c8428ce4949b0524808455d88d615ec24190650ab90a9e15182a709fa14049d18ccc8f271eac526908909321e4c3104a6f871e03743f74a578b8233fa529cdaf026e35fa527c3e107ce1722526d06f07e121661f283e1088e1524258448f965e123c59e459d8dca4402044c08905ee40aa203ce05025a38ea044d339011108262da8f5a8113064c082836106c6065c203808883a304b47004089820a0f2c0c98859041207441af8361069a02245298a571c390226082817f032621642ce820906be0d841a68089149e38ec1fd83f5002a11245358a35149a048c0848e0a949f29bcaf18a7481134044044808f002a11240918a4e94a70224529808e94d350b4a27485983262162523c399072e336a42cc19710b21674082835f18be04141b08363080e167410481d1020a0d7c1a68a47044a3d6c1fd83f514a7005c8894a4790b2167410481d1020a0d841b18ab126e2291c0bf835f06c20d341938a530c2e29a4090811d08ae4b8a534c07b14b1294e55f8a8f14a61d4c34186cd061e4c9466f4a59a89a3ad2527ca6f14ea29ac51a8a71149a0fac0848e9290b30bdc34b82b68b3b13bc2ce83cb020916760c984d909d60824082836106c6101c2ce8aef02fe0f042b68a4f1ace433a2cec2f7020a0d841af81d10412105c27584d914d20d8c20382d302fe0f3c42c8101069a296422781210b3929660bf8a588b3b07e42ce4859a022023c15b84450892199c2b5873f149e21647ac4a6989d608240e8810506c20d8c0c983cf0202101c6d78a69017a3b5a534ceed085a3b8c32c93eb1ad2178c55e4a67817a3b6a52aca6714aa149c2918afc94cf2e4c5ce85251611295e10b82191cb929565568afe948f2aac56083eb1549290617b82b68413065c082836106c64ce42a341d183a22bbc082836306be52e41b0834d032e064c0bf83c1079e048410490cf0d5e1ad45278cd51aee29045234a5198ce2bfa521c27923dd0746082836306be074431a834d04f239fa16dc2db22cd07460c981d1020a0d8c1af863506c20d345998101267256349e38197297205fc1e781210b3b290c5288407880e1672528cd9d1d7239dc0f78a6914ce1d4c5304a43948e2904521812d02523982520ca5114aa042452087531491295654a875315192946528875314ad291e5238a9302122952762c44708aa18ea737c45d07f92966023809a841352ac52c94b70add0746082835f03a607441a682089c2b109c9354da78d8e15541c99198861f0e2c1874d5191521aea670c555072650c266fc333289d2cde6a8857e966b24b40134b01924a009a463cb01118e2cda580cb351602177c5814b358bce17b459a4cdb807a0262633cb0b0aaa2bb2368d0730da1317e5378a790bd629d245fc8bf0da12eae232863290b33e2495e8f9c880f049c42c8406974b04e40634b8d9b3a36240978dbe955f030409d81331c012ab65c685291739296622284490add293e5568aaf14b215445274ba1a1f610ba59dc239085e15ec0634aaf8aa615545574acd848e06ac566821095532cfc3a38b40891f1d4c59f410b9552123c09b810a891f2aa42474b338eee225a172c55905c92ab655c8aad0ab22942596c6af0d621df2595cb2b224a00fa595c6f10dde3d6a55bcab72b5217942f88ba8960f2cf49938b0495e70f84578c6290b852bbe358839b219d2adead48c670bd22eba44cc899143d2aa609a812b20a928fe3a38b9e946328c42f085ef0bd62eaa518ca310bca17a45d24a31974217c462f48c79676178c58348998bda25ba448c5290a4e279a42cc5290a4e2aa2311c62310b22cac2ac8b3290b315542a98b2c8c472bc4577855115e50936023824d013116762038a410a4628fa203ca491556149455b41fdaa562af20eec04701310756a03821d043e389a0e5c4d92002131a0dfc1d51e05030606080c682ab17f48d440c18182077476181fd202204fc73780b900f222646d381bf085e44fc76484ff024e337c66d846b0aee22449cc84990a5a215442c8fcb1046211c8689121214243e4069838b02aa3b1407b83db006e101c497878b03961b4c3c441fd83ba3b0c0df842f1132369c70a859d1d92031c235923d1cde141409481fd1d8a3cbc80b459d9c2a06fc21788991b4e04dc2ce8ec508de031c2bb90168b3b38540df842f09fe07f2182c5770b3907f6060878702a6057c9d48e6e83bb077476480c71132369c21391c3037e10bc0ee8ec9018e22646d38427293907760ee8e15018256dc9b741dd9132) (q (ReplayFast.packedGroup 6 0x103262dcf3b297131667dd803e912b04dca1b8815912a205409b812924fe45b474f4815825204dc44a881508da3ada40ac129112a04dc40a8e93084e39dc58e8481019620fc8279128902b04a409b88951cee10aca398e9f28de20547594895826a225462c9603007d31660938135025222546628cc708c2316474090d50956142c286924107ea07ac21693eb1d05316609a8129112a316c217850918b1316e09a889518b6030409381290b2633146638c7d1e6a47f47414c5b884e486262cc42708c2164c8b8883d25763a2a44ac129112a12aca66871f0dce049c86a85090856316c10b81290856049c44a90d50a1212aca6686e70e3e316c62c82251cf5316e935846b08f63aea62cc4ab299a1c7c9aa821318b519ce10b8672912b10ac44a812918b2353468c8e71102a3a5268ccd4d0e3e164c8c2849926462c7423582171cf1316644a8129017a39c474b821f18ca3a6244ac129024e08a462c88950e2e316e32783cb015a560244acc590856316c44a8ebf08da342697b94cc98b73a5ca008e9898b30f2c23082370e3e3534b0494f126be40d444b842b1a124aec41e93bf1d2a3a6c60cc5930af61cbc62c8c5b0eaa3062684ce991d7a3b049df846b2791341e0f48a6499ff085c73a4cf787c2171a679c71b0c711c361ab820e8e031c0438691008e371c2438d91008c3320747f3881f211204e437a853108821862677c4ff0dda38aa675c42724c933960d5825128c1337e0528c92829f053cac64cdd8856487a66cc6d721bd072e07381ca82b30e2c83a81590faf1f5c3ff4cd587064b0265fc0ad2af2057c00d809899570ec410a826499471bb44188fd0993f15dc27f939099371264a314c97883e3d02640c219018131f6235923498f3455431c4c7381523422633c7670e792ca60e981f4959f2ca458d80cd159d317e10a803e98bb3ff413e431b841608340d6831b234930d62bb93dc986741ac8904c098b9a3ff4a304bdd8aee2e625ddd11508f92ed621290928a43148498a4bad8b56471a5d3d1ed103d2e8e97f809a97271bd48ce4b8f8a461d246d34b7f8d0650ba5bdc2eb2591213e34382e5109e1aea55fc759157d2dd617f90609583149c83492cc957f0bac825936c87470e8ca924aa586de40f254ac0df01f10be634b82f9056d03be077933e95170d7492f4a719dfa414c31c45cb88564aea1a1c46d271107ee24c949480c308ac0fd8061268233245388235015a0d0c65181290b96341c0a68a448b9729c405682ad046a0a84544406194e2172c675822b03f6328c69280611549172e0fd822b1a56172c33d866d1a0e1ca411581fb0b9634d437a81391516328c03e82270f564224aa68d38951729c415080b315152a3e1b48724845708ac55f8a708b9755dc538422b84560d0c65980612a6a32321a1c0a714e108ae5388fbb068632fc0fd8a7119d608ac5dd8d18868729c47dd806106862a3c63943438c1e01840fd8a710cfe19ec33680b3045633ac2e5936f0e520d0c547c4271e2d0d0e11a82a30542302463e406194e20a94151806104562b02030ca9514e255dc6ae85fd16ea07ec11a867f0cda16cc2e4867518ba17445bd8cb319562a3c212906d04260d0c61a806129252dee9388d5c96eb07ec69280930c1e29c405a82350cfe19b42e592a4952b07ec69c8a71157e2a545388d6119f63eec66c8cbf0052568467590cd1a9e34646b68419248d2a5653881fb1ac234e46ba80931f7632fc01495a1219a353c6b68419255507ee53880ab03f517162e78b1483f729c454a95771aba07ec6a4842b24e217f464b41fb859e0b0c0fd82350cfe19b464681eb2aee35742e28b338b6a2e8a153c2a709fe356254aca95014e32ca54ad187152a45b46554a958156461c63980931a5e32fa538ca95210a2dd4538821319ca33bc59980930f4e206c9a74b7594e208bc66e92f519ee2a5433d866d05424514057959119e52cce03f8c9a95df51943d14a958cfe19b457785c50c1e2a52577caef0b6a2a52577c2cf058607d463c8235174529c611a867f0cda0b3c16181f725e633dc2e285b514e231e45d14a71a5e629c211ac23504264bcc32995c904692b06889923a868708941118c9e846b0d0c11a8abf854a3a346ae426f88f216240b590e2846b0d0c599828504de4b4411a8aef1a8108d6560860f0c9e0d0c599828504de4b44141867501562afc33d82cd295a1d0c11a8b7516f610aca704b7b8c1e19b433f85c50b6a2dec2e88c3296eb183c1a18b3305060a1413792d10c9e2b0433d82cd295a1d0c11a8abf082e165c5ba877f0d6e16d49198885109217cc5bdcc6519552dd620b8abf0dce4f9caa642358cfe19ec336823508be00b480985c507f20ff439484e316e3165c3bf4ac18c1e193c1a18b33050a09bc968867501562afc33f867b0cda0b342e18ac1190210d4a5687430b6a30dc619864317b92cce307834301562afc3278b331582029c9ab85fd16e222548878c7296e331946514ac1868602ac5608d2496672ccc5b88343257e02ac55f8b7518e634bc6554b758cea0d0c0558abf16ea2dec642842b18c92dee20f8fce96eb2afc20b8c6496e319d457e4b338cea2bbc6a08afd885a09f2577c343015632346978abe95832afc1a1864d191a4d2c6ae4a8f812617f47dd8a8e957f0d0c33f866d1ac2024c3078ac1192e) (ReplayFast.packedGroup 6 0xf841f1958729e528de1f18a37241e3dca75bc3cb03453a6e8d782389d33248c4d78333139d295e22e8a569b8f38240968e509abf116c255938c8cd719ac6af4c438282310a622c81b107e4b5a621c15f1e2530f618c823125c930de2c98542881310242ea4c2789fe2fb2609c46b2a7d300e6e38530892f004c00a84bf092e113c2074bed8af246725efc6af09e122866e788a11e8d2f5611c821b02c52f163a68c4e97172f545ec874d17912dee1258cbe90634e647d984990b5620c429843a38c5a1db4393430186020e8a5a5c6d50d221d7439142bf8aa241cc8119431057e4caa0e8c0fb03a23872594c6db0e512c9e34985c295bf265c3aa8994954f1a0c96086bb057e411a0b7c51508f205ba1cbc399072e027a2c3c0dd070a1fba1cfc6830ea61aea1b0c36120810bde3b78b7484db310c6098c2717da09b417b839f178a161c1939177186e2b7c622833f164e54cc5534adf85ee0c9c8bb8c3720062a9e2f68b8a8b0f0e7c5e28c2717da09b417b8c430b0e400c1b68e991715161e1cf8bc51886309c5f68c3d114e219c6098c310eb231143bf868304720d541b58c03164e149ca27439f84da310c6138bed187a22bc3cb8c1318621d64175839f25922d2c0be8aa6873f0cf419d8c45258e2c9a136cc43184e2fb461e88af0f2e304c618875905d62b7c5c58b2904da2f1412e839f1f622d2a136cb2915be2e2c6188c131886309c5f68c3d115e1e5c3ac82eb0b0e09b474d8bdf1882080c601832f188a18b45bd426d877a058c1c18bdf04da2a9a2c3cb2915be2e2c6188c131886309c5f68c3d115e1e5c3ac82eb0f061dfc3168b7b077a0e0c1c0858696f70c9c12a8e9b17be2a9c1018c03065a3ea45934b2995be2e2c6188c131886309c5f68c3d115e1e5c3ac82eb07720eec1c1838104ba2dec5ef4adf984e2fb417a8c3118262b7c6218c3d115e1e5c45687950eb20bac594832705661a8c27d4b2987720eec7e0838304aa03e45ef804f165130f66098c310eb20bac35d8685186e30f4a138b8a987b0bac35d8685186e1a0c62285e7188230f42d095e8984f310c6188c130eb201346098c3118860bac61388af0f2e1d6496483b916960e0c5ef8095154d309e1938335066e0ce41948bc5164e311460186db154e3104316818715be03346138e9f8a8240621cfc33d188a0cac19d8c03164e045e08b839f15153a6e12b825b178a304c1af82f31d3345dc2f68c3696f7300c1018bc48b0f300c1018bde8973038c2a9875916f60bac40888a90b0e12e2745d4150c6938be25585469c5710cc85c465da6a2020a25cc4b90cba1aea705ca6f0f721b62429c12d1dc512ee34a8b7485831ab41608853097537062bc85771d61369e0728e0a827b039409e4159821205626cfd1f10141367649580cb13cd35de47d89211aeb03344934d73819e032c47f4d6d819224d2537c6ab039a29ba6b4c28d0ed6195a6acc2f306be0f5a6a4c45d07ed1b46368886a9a734b141084d199516084267fc6b52abd1eb63d695388747074c1d14ba7974e0fc260cc5fd21452ed60b5819e8ba7314c62a875518290e7625594cc81cb039409485d31b36569c07d8127176a118438f8d4d1b3e0e741e5823706fa4d7cb048897206a369460c8da2873b2ed438f8d9b299a12ac1ce8d96976b366c5da8da0998f1654a144bb5976a364c7dd8d970956533437382250b6a4d625dacbb51b2e4354255850926aa367c68c8da48ba703ec0948135198e031c6a48e7522b23a442e98ead1ab2087c2d987ab0f4e422440d8d388ba7331c094812701f604d40638d490e3e533424c859308c2152422b844f199e33346628cff22b23a446b68e9d008610c49fa81150ba646d4319865727a235a43bf4d6d88364c8a6b4c8890a1a35349aa83cf0e2e165495491b7033e4ce41bb4d599cea422c7564cc7998e352609480fb026a0954a898e2e998f334451b8cc69a73494431084992a29331e6688cc701f604a409a81271a7245646a44d4f8e861dfa6a4c5951d020f3c08080a9034934e68ac8e971d36422c3d2883d113e3a3c9258e951a3311ac2bd8cd3a5d2422a668ccc701f604a41478cd2998f03ec094813519a2331c8ac8e80998f049c09a812901f6334468c91590462331c74c4d358af634aea088482998f456438f846123e61e9441e92bb2796227c20b85751d1e1524663844f278252e268cc12901f604d46688cd3a2b239c2668ca3701820e762128d1881f704a409b807b021603946ce8ea91a5634d474980fb1cee0e7475a845d22ea42b410b81e90b5608fc7e381a7046251821cece771d26422c3d2883d113e31cc74f40fb826e03940948d9d024e01ec0858ea91a6a3a4c0158d2b016a03ec52c8373083e3c6474f40fb99a2334c01580fb046e0e7471a4d35826e04a475480e51b3a109405592191ced34ae2198e931a5602ac73b4d2b882e4862665c1e91ae5225643d92932b7d2056397847305b717449fc92b081cb225440a8129026a049c063859301ca1c7c8c2849909563a4416d8cff08524c8a16dc5930e3e4614056823729e24ce486140e58b26333c6668ead199602b41e58fbb218606840728e9102064354846844f05b5332e7568e75017a422c10f8e910f5612ac84494cd0dce456a663ccc91996331699694f9094e1c2a63ec60904625072206c6b50d66)))) (q (q (ReplayFast.packedGroup 6 0x24e41bb90270d2a35d2492c76109da24d23b0d07f0506248c123859f004a006400f80230eaa1d643a78937125624e449987610daa416434d869d166a249c49080cd11f613ac2f58924a0ff0a0c491859f003e113483f910f126a1d643a7892b127224cc9678fb90141443e141892320fe091c2cf83e707ca1abc2c9892b0ea224cc49c90e3846a1c2c5a5507f8b3e114c2238549126e152c3aa84df126941ae229869510b1401622a802520d53d06223801921c53b0e49b89350ea624aa1a9c3e10b26101a141c3531d8609e61418455004a09e41054ec3848e19641a94ebf9d7e23c21a9c8f307ce0f8c1a98ec305020b1c2ee824720fe285c22a80251e8209c480282869e83412c7a08a0f0d262dd283fc2810cb13b0e1238ec3051a1962761c455004a41fc1a98247088e0f8400c818d130a02440ea8e171db6089c76150fd92e627842f78a12913322645074353848e167c229844707c2008c1f183cb031a06040cc811f06a60d9c2a490fd080e02bc32c843525be277287ec933125624dc6b4874912710d4e12383530ca224ca1a9c447003202440118453023e0f841a9840781f6101a1a9c44708a61154012854906a6083a87dd0fb21fa282c3a38a08a1fb1d343a98a2ca1f728a45158749140d43de1a6820ea1c702440c6808ca1bf1a6c2584faf87ce0f8c7d750cd82123a02707ce0f036606d44d150b9a17228b43a88a08a1731d5c3a58a0aa1471d5c3ac8a28a1274154514875914110c8e22a844707ce0f841918632a10b0db4a8b50758ea225bc9678974a0df28ac3a58a28a0db0e9c810506b86a60d9c1075069831e23d282ac7550eae281a823c9130eaa240a820c455004a55c480283d6a07b02740c080a0a00b0e54108427593b617644b0424784ea091a163c2c7200937561f383e31baa272280dc5ef0be2284279ec3e707c6175278ec3e707c628342ec89689af727c42778d3b819a245235fc9f3019e26b2123c59f1a761afc12383e707c6285c2ec85dd059e0b1c1698f1d1132406c4e583d70e363b3c0cc88f28d7f09d435f8f3d208209d435f8f3d1e82091c5078a1f13960bec6bd859f07c228943a394a903ee289c169873c9e833d0450f4f3d9e3a0bfc4e546bf84ea167c82386af19e63c7481e86bf1e7a412c507896f0c6217a451289dd0eae13a4502504b8bc625ba823c275203641062ef8a1ea037406c50f503d86063c7280dc3ab0b3e1adc7818a0f1af718c46bd50198126349280bc6b10daa4402809c9cd0bbe271a805c455088e1c6c7f8c2310c753f062ef88f4951b3f0454689d89f8317847e04fa993d203344864ec58bce17a44ef4adf87c20f8c03384349487380c71382151c2d09d6123865684932b7c4c84247804a3ea47f88ec51f5209d4314862b07c60f9c2ea82470b3e3f3c52182491e5d400e80589868493092480185e720153cbe7978972a01728a419e89cc9d7f3afc46c4a43804a290a801c3e107c63c2c2e88f149d8b3ea413a862907c60f9c2ea80251d8a47ba800c43509d601aa7e7c3e707c20c8a762c59f07ce0f8413c895b06471a4c2e442759f520f8c1f385d5048e167c22a80251f9e28348008ec522aa082c107832304ea09e450e896b13921d443a785ef13fe286427489daa0030a0c13f862d139225ac4ad8a1b0bde1d5c4ed84e913fd3fc613a91ee9f9f11542238fcf045a18ea7e7cfa90b3e1154012862d041609ec13a8279259e3f3c4b489c7142a179c2f487511422276427489fc9f9f0f8400c801f07c617842ef85e312c225c421a8fc789de01aa7e0c5df13bd3ea61168d7a9a770f8c1f385d507c23484abf8d3a9f3b287c50b8f418bce25ba79ec44707ce0f841f285c924213c7622a8447205e4184349863299e70b0c3369060848f167c1f082471a760f841f18d210d621abc35985d1143228743a783cb1391091e22a802519e6091c13a956e92b73c7450d424788aa33cc1f083e3004a006400f8247082e4b7c037827b2add091e11b8455088e33cc11a871b0c760f841f385c90d260f8c2ea8f3d048e10d2124c9871306179c4ad4247846a11540128019003e082c124824704f63f340354f3d92c2277c79ac5e713b53cbe4af875512e13c7650c875513913c664df89df0eaa2782679c25500c233ca789c453088e139c27685429e07289450f875513953b3e5028a250ea6287a764c9a10ea226b2760c21913013afe2f388f49747006400f844d012a2e8a2b9c453089a15ca6eac5d912bd34462128f4c86bb0d74107459f8b3e02941f1859f1a22375472c8e4f0152450c6c84eb9801606ea6eacd110b3e0f8c6ea81631d7247cc10b80a90f561e9cac38de10fc2413c99181e70f1a1f5475dc005019a06ea75ccd110b3e02a46ea816323c6085c3958dea9a230f842cf8d11014a390a688c3e11baa058c1f18d109bab02b42cfc3e11d723d5c6ea94f30b3e02ac0b14eb98b3e058c0558eb899e71154223823719e53a6e20d92469bab0f841f18e9b2b0e3d342108dd49d37006400f919a946f0f841f18e9a8b3f0f841f18a370b3e3a6e96f94f28b3f3aec22383e31d7e39647b9914529d6167c20d8f8f1d62049c0a48e9a9d7f3aec12a88f30cb200641f1952924ba393a75dc019003e0f848d084471c86167c04681492a6608e415688e0946f0f841f18a371a233d5c6888f4c9d73) (q (ReplayFast.packedGroup 6 0x177c6ea44078046082409384530e1a048c14183e10a7a272c0488407050614f46ba899b139a167c4e8874713ee273a6bac59f050614f44e58091139a27443a38d75139d02461048127048e111c00c8091207e022a29ec59f048e14f43a7864f144d14f62cf8f130506383c104870d20d21d8429e835d87c20f9486f835c8ec31d8410450698412091c39387618ec214e41ae470d84120a0c123859f0742383c8348f130db61c349b5870b06b941a62cf82830742383c1048247139a27443a389cf0db61c349b589b91335383e7079122a0b326bc084830f0ffe1f3c09e504389c2240a789d06f0eaa1d3c5164d758506167c150869d202e27443a689c5004608240938453048e1c3469dc12306a52d2e35886d5046a44024fbc59f0506082450489f713a21d344e285391371282611a89ca93ef1b5435891010d3626e606789c08e17167c1f383e107ca1d643a7870b0d3612c429c8e0f140a1ac436a823520b51c2e385871c92a7082409384530046254c0918ed120691c7612387270412049c22383e100321c7412387270412049c22980232485254e1f08127088e006438ed3e9080d1c2e104812708a6111c2a2870b024e114c1f080230d7e3ee408f8fb50e3a254c4cc80cf1365254e19690cc8e3b250406789488e17114c22381270a8a0f9c1f083e500461c7435f86b11f72409c385811f046a33244a9810913711d862cf82090506273429d853913de1d8406589128ec31a74520470d8d3a1b6c1ac87228a7b1154012836d041d14ee7078a070d621b54789823522021a6c34e835d93de033c4d4427f87ce0f84a3b420984fe0be413f835d04121d84123859f0a761d54504859f0a7a0dbc4fb453b84fe0d741048761048e167c386853b0a7a27de34e90431c1d1c3622a80250e1914ee2cf835d212641a43b0427f86ba0a0c123859f07c227dc5a58d3b1e06424c02c827f145241bc30b8d75130d09fe5a589f70b5634ec3b082090b3e0d74849853b0d4a0a0c781824707ce0f943aa874f135628b4813827f20b20dd213fc1b7037225cc13f89889a772d2c1ae82090ec2167c29e8d3b140a3c4e3ac8a1e9a77167c1ae8b4b0ec2082429e8e0f0d6227dc12383e707ca08d43858f130eb226a40db81b91a76261c13fc27f029608f2789ca071e2641de2f689669e270f9c1f185d90bbe27fa707ce0f14161d3c5034e0f8eb21d445154d3b92ce1d644b84b4b86ba08243b082470b3e34ec29e86911c1e3c4c5a586c312ce1d444ba5055944e1d445024f138d5e08241f383e519e61c2a707cd3b0d221d84104853d13ee16ac1ae82470b3e3b2433d872306e2383a764c6af07ce0f943858b4b036e3b2269dc9f70b5641544d590a321fa08243b090770a7627c47898d3aa0ef114c22390770a85428e1048453088e138c2748542a0ab0d742cf875704121d8482a89a7140a14ec4f6907f819a13b44885055848e193a4fbc35d04121d84123859f13ee41545938a1313461d5c4fe853b09da3ea282ac3e10b8e284c3aa8a1093ef0f9c1f0853d124a49244c0c9fd0eb22842492c3e707ca1abc59389fd0ea2283c8718a1486bb091c1f085c705060f9c1f189c7130227dc4e7835d12be17648b9901313910d7614189c713ee273c12383e1130201643b0892506e20d747074925850627dc4e78761041214f44e289250506091c2cf869d28421c8c4e686d50e9a27424fbc24707c2260402c82830b3e185c4bc89f7139a1d1c3a989d1138a091c6bad03f214527de141824707c2260402c861712f21d846ba89f712bd35d61f080591aea5084492c1b713350d761b7836b139e185c4bc42098ec2249422a828304120d744e742098506091c2cf83e10b8e271c10486ed00b2272a6bac617036e25e41b5899a93ef09fc32c470d86d61c324c0c283139524963b083e10b3e091c6ba8b2b124a0dac1ad89810b3e1d5483490549303167c123907f0eae0f9c1f18b271302281450789a709a627dc0db896f09d227742ec8401142d41fe1f083e31e921bb47a24981848e2c9c2cf875707c201643768981041227f44b4824707c2006400f903f09da07ac0358dcc9303115413f830303ee570cac94925848e1154012910f13020c0c49295c3041524965938985141e41fc30b8925134d26061238b27130225bc4c281b5141d26061238b2707c201644c0907f0c2e383c4b4498187c2091c02c8b270b6a2602887c59f0eaa1b9c22a8025221e41ba6bac4551aea1d841aec2470e4e0dc4012835c9aeb35d42cf8a290e9e28b422a802520b2443e1058455004a577c370820ea147007c2269369013541662cf82831e06091c81f88f69413428c504818f11ed35d63b08d7520b2443c88ac36b2841443e4d591150d86091c5938a130d2a443c1f383e309de17644f085e1143544564d58247164e284c0db8972a2271a54258510f922a03344f84b2787ce0f8459350598ec2091c1f383e120fe2c9c82c507f88aa00943869420a0b335d45098989037226aa6bac761048e115401287270d221c8436d8371041d24961f08059037226123b0c283048e167c491907f0ec224d449287570ea224dc49c86910daa1c82492c92512421d8417c8934924b24ac3b0893520fe0f841f2892511f6416449b8691096235d282cc2a90ec224d483f82831246091c2cf83e707c20f94373874b1656) (ReplayFast.packedGroup 6 0x72413c83a1144d04f62cf817f0ea60724091815913a2271409e858d2069073635382f101f21ee481186610fdd04f62cf817f0ea6048c0ac89c5027a060c472413d824605642cf817f0ea6271409e818f11c904f60118453024a048c4a289af0d9a167c3a989c512463a6418781090ffa1ffc3e7813d0a522704821838b053a072409189d101ba07349b241598b3e05fc3a981c9004a006400f802302b243ec7678d69283505662cf875306ba049c2298023030a06640cb811f11ae23e44688159051a238a0acc0dd0d9a0ccc0ac854f2ac50d761ae8191033223521aec0250032007c011892b031a506a1a6c62b0b8d0a361a78fb484930e54179834d07ad05fe0e4812308aa00944e68a2b073605fc17982491ab243dc1eb4249824627342cf828d0b363b3a0bfc123139a05fc374828d126a26a409189cd0b3e3b3c0cb835c82ff048c4e689a90b3605fc12489128dd3063447a459d8d3e18ea0bfca07024627340e48a2b0736114c223801900460bf40c9817f03120f5c4aa811f126a15240458527069e26ec0848da6869f115401286e1069e577c105424991ea06346b641c98246167c39681c921f609243a389cd0b37066447a435d8192244a146c28d11e90b5e06589368583115422982d7072a1672124c1c90246273c2cf872d21f6066447b41c98e5a09240e482a106b907262cf81c90582137c4f6907f134d0b0651287491409072616081c909de138c48a889713e203344d541c99f9e0b040e489e085833f3c11a82490e5a167c3a482c113fa0d742768fcf1346137c7d442c18b3e1d2416084ef09d2138c485889713ce03344d042c18b3e1d2412482c10b361ba425d89e68dd3137c1f383e30bde258c2ec85e113d5166e4eb84df13a50b062cf874901220fac16089d686bb1abc22a84530d2e4404372834d28410b0604883eb09da225c48280cd1339092639681230122167c1ae84df13823f3c27489c707d626fa091c0910b3e0eac091872d0e960d7478984e909be3f3c4f089f107d6284a091c123049228a42cf83ab05823c642cd85f11e5d166e514859f1e320f9c1f185d90bca256a160c123049228a42cf83ab1e7a256c2f38f2f15be23da124cfcf0246225c4d581c913c2138c6bd41c99426024420b83eb13e21a5436190fc8247167c3ab812304921ba40e490b92bbe199c361870c83931ba409182490122137c7e784e91f5e1c7426983a52bbe4da43a086670d8a1b842a784ed0d86166c2b283850582258c4f5890713ca07244d942c187d625a4506890d13ea26dc0e4c2e70392037c200829d0581166e4b089d313b224144ea89b113b60b9c0e4868d01be1ab4243829d0702166a374c12304920244374870b09be4da42748fcf0e3b278c50a83eb13e51c2e2cf875701221c2c386c70d1f9e27f2386c9671e7a178c4ff470ba82a225c36189fd13421a544f383eb13ae13bc066890a8dd3007c22680a08d7f0f841f192de8acb253c1f589488ac70ba41f383e30b0e29bc0e388f10bb2236213ac3e707c609d2124c59f0eaa007c22689351e26159412489bb0dc2577c05042498b3e0eac12490470b3e062c8494249865e1b3414e83ab0b3e1d548498f130ac615944aa838505d2037435f87e5039b07142cf83e707c617744ad81cd049250d42a7815b0fae0c322b1c59f07ce0f8c35586ad12b627e42ee856305a61d0235fc59f0eaa15944aa832f070a1ff481245658b3e05ec849428387d627f2091c123112e167c3aa83ab0122424c141835313de032c8238a410d4228441f584eb1e310d4e1f083e50d4612c2141c59f0b26424a091c1270b3e1d5c1418123048e13b44d080cf13cd0a0e3aa83ab212626a406480cf208e13844f742479ae6267c0648906841327b406789a68247137c83540918b3e0a0c104809106a6048c123835d0aca137c35f45658b3e091c2b2820902461d2c4d586e901922452374c0910b3e0d4c123828309da0d722b2c2090122048c141899b0192033c48184e713810d7685c89d1139e1d244e2424782460d4c04886af0412049c14182470b3e11542298447004a1a4438e85650a8a0d7427386e922021b6c385917304221c344928ec920e91c364cd80c912051c2e82a89ca8dd308d482a8a088acb164c38e453d81ca389c0958e0486bb1c7409180910412049c22984470a8a268427380c912150d4e048889705060d741a9899b139e02441048127048e167c1f383e107ca101c5958377204e1a544dc435d81221a44679901686a702441048127048e114c22383e106a6139c2a5853d06ba01647ad852913d914f6104812301220d4c27389ab0a77033c4f8435386a6082409380910246101c12383e106ba01644d380c91221101e22984470a92137c2a5435d84120cfc1f0895322490d4e1048123122a03244d54123912e024610482830b3e1c3429e81231e0602448498023024e114c69d41238a7a082438683531376101c011812708a6048c2cf83e10a763ee44aa81091992405c3b0869d06b90d4e29e840706a61c2c150869d202d0d4e29e859f0046082409384530e1a048c1418f03212602441a9453d880e008c104812708a61c340918283048e167c1f383e1139a14f478189cf1d32016479e86e90dda1d4c4ad89c520b225141d385650e7e199c2e190128a7b0a0c4e684071412405c34c89c70bda))) (q (ReplayFast.packedGroup 6 0x13436d81170406229474f88d70ade237481188e92896158c47588d109b2228a1b7c06f11e601a42238019011602344d3875f11f208ac4728371074623d43a2862d004a008c00f941b0d3a4b1c4ad872911a223a43628969288901be47988ed0b3e1c4403483e707c61db43af892500de17641b7822b00d2114c1f2801f089a1bfc08b81a30ade257c0e588f511f2235c47489af11d51bfe0128019003e008ca0d88f511f2238c46c88e1117e01321b7c06906de1bfa49ec987131625f449e897f135f0bac42749ad87ce2bca4b4c387114a41cc46c86a891db08ac4d688e512d223b24d6c0690d22268a4d3c3712099268e4cf88ec8e2308ac38881a4924b08ac4724711924a1c44480c23511e51c4601280230032007ca0d8711133e167c11588e5064e01a41f383e5216e405c35788f911ea0e1c55f890111d1267e11588e500d21d444798999969623e2388c22b11ca01a438886910b3e25a63ac88f4924b08ac034845300462494a61920111ca23544b488e1066e25e434d80cf11d125e601280230032007ca0d806908a60f9c1f2844d202e1a0447c90c711b210ba4b4c0250046006400f941b00d2114c1f383e5089a512434e88e9202e1a0429288f9218e23646b3495d817a38e2492c10b11a91d8e4e1855113a115562aa89748513042c493422b80d241444928069051223a434d822b0032009400f8023120214e4a0d876312d20b148204763804a008c00c801f00d20a24474869b120214e4a0d851d11c21d143b188f911b22cdc4ae4969924a01a414488e90d3608ac2cf83d705860bfc80b88f50e9a23e2492d00500d124061f083e5096108ae034890104aa01a4048822b12d21a6c80b88f9124a25e447649858d22405a4bcc06907c20f944b4853921bd25a614488e892cf1a6c80b495f8d36256a4aec0690b3e01343b788f492b70f841f2854109610a26034839b0511256634888f4851323e4479806907ce0f8414489238d322bc2144c4991246249447680910512078c1f08019003e0f8c800816692a702447e784e902cd24962cf80690e9a0bdc47a492380d224063b988f291b3248c480428991b223cc03482890ee6195a2aac9250aaa24ea034c06900dd252650885e7141924962a785510c862592490c41d1241248e2a785510c8623aa490c4191b591c3638689729223284c4d18339138d24062aa88d691f70e0480787ce91ef0f9c1f282a12909239e4bc833912ed226e01f8215266d065e4888197134d1ffe50f8a170bbe283a3ebc0bd1ea51d863508a4e80d323cc03488f68d1f0bac9b6464387ca0f8c07684c68b3b0bc435d457385e20ba44e6406d8d1e1a0c4d440698b361d140128019003e008c2ce872d00d201b42cb877f09c6135ca0d88e911d615442b946178b361d144e289c10ae7148c15f886b0afd01b62ce83e707c6176411a83e10032007c1f188f111ce28dc03686170ae60c0446e8643051a3d2c20f8f548ae723c439683e107ca007c22683e311ae15cc0e588eb080215647a384251ed9185e357861680d3166c1f383e30bb21ddc03487608f832a3478e89db0bd62862034c59b0ef61ddc17d859d0d8e1d141f383e30bb208d41f080250032007c011843500d2013c47888f528362344178839f114a22b483987950cc21ccc46b88dd0dfa2a5447547338c861cca034c3e107c601a421a476191e2239c30bc5e511e916762ce88f9089a007c04d809d046a1ac45d18a368b3b1d843eb844d003e02740e9809b0b360f841f18617086a013c47c87650ed2159c27a86530c1e16740fb82df0f821ffc4e189f91d1226d23ffca951206240474489128f83166c3a287b90f821fe445794430fcb27343e789ba8b3b115422383e707ca409c101859c8faf166c3b588f88f9f1b341c0832f0619159e09183e507c603b4263858b0acd048e091859b139d07262cd81c914591d8603788f308aa0094aca406f8ec223d451b8019003e01ba3b0c6b707ce0f8c2ea8ebe80df3f1c037473f86720cbc4cc470d92ba0ce44af470b8d16511a374c45725411b0e3048c3c857f1d2415f4697ab7a402a34ac14d198d053e11d814e8cc31d24670461783a63c2217bc69105ed0e6e1cd957a8b371b9c09e4529802e4972281c0491b850d46110889a869f1184b04430f844e4e72160c4730a050a3621292a2850708549a24279a68245a2124c3e707c617620cbc0cd13d905fe2f2896a82cf23bc47383eb11d1056614189e6827b04f444b8123027a05640b38fcf138e024427389c107d613bc4df41679336240c0b380cd1381059e7e789c70d2a138c36189bf0bde257a0acc13d02b2064426f8197112e059c47f89210196267a0b3c247124e033447d4159827a072422983e5089a0f8c0ac82d5059a0e6c1cc839505820f0450589bd12b215bc34b84c7135a27ec1988f3882b3056409e82ff07ae059c0bf8159046219620bfc13d02b205fa104c3e107ca444a0bfcfcf03921154012820f04920d3c4c589ad037228520b3c159027a0bfc1eb845508a6111c0128167041e0d442a48455004a43dc22a84470c723d040e48a27027a008c1bd9035164e41ac76889851266283c448861714b1059e0ac813d05fe0f5c1b28d5920d60824499415982b2072413c8a27078604f417f8019003e008c633874102ce2b34816416788a611340b3945282b3) (q (ReplayFast.packedGroup 6 0x72e49383eb125905f60e38089046a0e4c195859f0ebe1ac422984471e7a23dc36287370dc209fc2a4817d05d61a0c1778275114e219c7df86fb0a4e0d4c493417d940e24d44dd852707020edc50c806907ca007c22683e3039627e42008f7502fa154c4aa427f811208d41c9832b0d6223dc37086a1038e09ec13f83bb056a509c1b5897104ba261a1ddc9bb07020ede4898573077220341d1c7f90fc909fe35888f70d8a022411a832b05d61a0c35d88a710ce1be4307827e838f022411a83930656167c3af81c714510e4e1c9808884f7022413d8393939a3cf42f289c8871b1a041b7c69f05090cee04482858be20a12195d093202e259c34c898107d6279c3ac89ee84f7022413d8a071e7a0bbe2f289fe85cb1a6480b427b846a09ec8498759202e1a6c34c806e84f7167c3af827b05d615cc1708a29122626a416589bb0d9a0cbc1dd880f10ce3efc99c89ee85971ac41f383e50dc2409c47b86a300dd09ee2cf875f04f60eec7d883bd064e0e0c1c082cb132e24fc4c7833f0dc24b1448f42cb8112167c3af827b07760ef41c18381059609d445688711f6201a417291b7012a250a172c54f084a1602165d003132a080c4dd427b84f60222142cf3d0f8109ee40888a904ea3cf450c806907c617a420d842512e20a2c77042758b3e1d7c1cf81c78bca3cf450d4167812a082a06fc235038d02264ee82350112037c0738167038f1d944c2812282cf037c04489dd01ce26fc4eb89df0eb20bac2cf875f13c2045c0b3839f115e1e5c0e3894725920c9c19c94491339071e06f808913ba039c08b817d00d1059e4ef89e1137e0bac4eb875913a6148c9b688ad10e2275c1f283e30afe153c9cb411789f626fc4eb89df0eb2167c3af89e107ce0f9408b8339065e26744d886a3204d045e4eb89df137e1d642cf875f13c201a49618cd504f5039e11a89bf13ae0f9c1f089e30ea20e1c2cf80e713be1dfc175811702ce241427d869b0772204467f88a90e02167434285c313b1059e4eb89e300d2059c4e984cf13aa12e40be894682cf0bac3a8936d115e1e5c965411793ae278c07389df05d61d4411a845307ca11341f18167038e274c9b688a5204609d4963899d065226c408b856f128e228c17289d484eb0c9c2298447004a006400f80231602151419b833b065a26744bd89b10d3a18b459441c7864e009400c801f0046257ca248b01066e26720b3c3e7004a00641f2801f004613ec34d8cff0d021b6c4d8832d02cd039e3a8859f0eda27840738327067250844ce40e78ea2167c3b689e101ce23243cb88c310ce1b1c7df89d3259a0ba4273890481cf4e94330854f0aa2251c32189d48113037c034808901ce064c4ee8235202e1a6c34884fa81cf022406f89d713c627743b9859f0e9a0bdc4ef408993c2166c044876b13b902264f0859b0112258479e89db1d8a1ddc4ee408993c2278c363859b0e8a037c4eb81e305f6277411a877704ea277c34181c70112229483987330cc2264c37e8946811301342ce899d120a039c04441c793be166c3a289d5038e2314454804d151a509c4ce41c78d8e166c3a280690e66071c13dc993012a251a06fc0df13b9071e1c985592861059e4ad8b0081bf0dbc4b080df13be0bbc0e387450ef61dc43b489bf13c2278c1c386830d7622bc3cb922913b20b2c0b341c786de037c2cd89e1011a277c4b085ed13b1037e4b08069046a0f9c1f286af0eea13b4269859b120a27544f082ed01be1ab434890170d02278c36286db13620a741c683a3137e0cac13d8285132625ec0e387fb1f790cae2cd89e10d5e08d41f383e50d221a0436d89b10cb218b438d897b04ba0cac06043a3833201a21b7c36f13be1dd48b9859b13c10dbe0f182750d6e0dbc2cd89e1011a2a321b7c1e304ea01a43a2877b0ee21da44df89e113c60bac34186c70d76229445790730f2e4e943998993012a251c2ac89d509aa132448289d31e62033419393e313390b2e04689e10b361dec4df825b13263ebc79a4167876e0cf419c897b133a18ac13f408d8d3226b2037c22b13dd01a6046806f0596059c47488f3046a01a434d9017124a0234556859e8597137c4a9422b93be0fac508416789320234048822b00de0b2c276836f02cd0b2e115806f0596134c1d1836f0932249404680910b3e23bc38e83eb0e9e277a1d1c08d00de01a41f283e30daa418a1b7c925011a167c55588f300d21a644cc42cb84561264046806f12a613da115c06f09d213ac03482cb04561a64477422b924a23cc046859f00d20f9c1f0822b0e9e2bc4508422b91e608d4034901704562852165c3e707c2006400f83e3086a01ac2ec8fc111e10a864e69013138e17b46ea422b91e626b4034408d80de01a43b888f280df08ac47280250032007c011941b00de01a44cf875912b101be03780690596150447483e707ca167c3878703011a238417082a10652238c1518117204e1a0446b88f90d6a1abc475884f11e90a86034806f0e061c3c38b82a0859701bc0348453088e23542a2869b1346167c38b8703011a238419b82a1920225e2046c06900de1c0c387871707ce0f941508681059650e2045c9ef13d6177c4f4406f80d20064223806f011a022c1b8822b08a600941f2801f089a008c1f188e5283623cc31683a3134e23d43a2875f0d4e0dbc47086ff0536) (ReplayFast.packedGroup 6 0x8260e4827b0b3601bc3bb806d038a009400c801f004608242938935166a17b448d406f80d2063406781c9011201bc13f827509c6033a13dc0cf011209ec51484e304ff02240db427b8112033c35b806d038a25cc13d827f050b17b4509427f87c20f9430a427b819e022435b806d038a25cc1f383e1095a17b42e48a128393033c26f84dd00d904f627a93350c85033e13d8089019e0f3c1e5859b0cb22892067c069031a114c0118181023e022422381990a860724067806d0396042c761859f0ed624ca067c069031a1d9ca10813d019d09ee0e4808900d235a4191844708aa02240e4845300d235a4319818d0046060408f81930332150c0368ecf0b3e0f3c1e991770396042c6bb41cb80d20f841f181ca819f27c449b80cf135507260448069039209ec3bc877b00da2b7c79e8f9c84f702240db808908a6111c2a183e107c610d40e483ab00d2114c01180af079e06340c0811f02160a241ae891912722e3c49b427587ce0f8c3ff85d9113109261048555048f25242f685e3143108264fe9077140d072e0578434811302240e3c06907c20f8c0548434838b2b7c03441b987c20f8c21a408981120f8ca7f81b900da01a400c801f015e0404038830300da1a44357910101121b9c1f1906129fa0a3438287010f6e18f41138c188373022403483e30152071a0dbc06d05f201a40e58127036e048c0dc80af07c60224a7e807d0f561f8403686af0d7a0f9c1f295110d021b1400c801f030e01c4181824903c605dc05a804f0e8a3f3c0fb81c503a6091c13d820904ea1aac50d89a512a20ce4818427b870a0e0c49f427584120ba413a8957129e250434585b3067250f2104c90d122a23fc10485b30b7a0b84a1e427585d240c406e822101f20a7c2c387b8848f240c4cd89911392251414d82e31c15082648a833911fd072e03682f9037204040368089080e08247e78247039506de04483e107c606dc1e792df00d20634036819920d6114c0118181023e111c2a48089015e3f3c08581ca836f01a40c6819900da166c44b893700da26ac835853a82fb05f44e781b7133505f60be89ab066a26220bec33d11cd01b61f383e104ea09ec0be8167124601b20b3c3e10c9a171a036c2cb02fa09ec3a2827500da0224034845507ce0f840128019003e0f8c16c82e50d7e18ac038951d0baa172434f82ef0efe13540b3828504fe24f40d98ec513490bbe00c801f00e208d40348453004a0f9422683e30ef613c4451856f07323f3404a81e0828b0514847415980d2165c3bf8193031a0562172ccf704e90b663b082748597022413a83e304f601a4a7f8063056b0f9415a84f709f6162c26382c905b10ad634f8a4e850b0a144b1427f939a27044e189d104fe2512142c97112ca25d449d827fa03e213a0bec08902fa287a13dc06d04ea072434c8a4e84eb0224115c3e707c6406c54687c11e3a17642f58970838f40a4ab641b98d7e0222036c06d011205f40368a1e82fb0f9c1f185f10bca05f44b741b785520d04473417d8bb2285a0acc4fb00df114c13f406d80d235a411a808900da1da4091896705ca0a14037406d8726071c0368339065e05644d482cb1375056604481c7072601b419c833d04f608d4195859f0ebe0f9c1f181590e7e25dc101898d04b61c342ec82ee82b3022414286b107c252a447b406d838e022411a83930656167c3af827b02fa01b40ac81b905d608ac49589a1036e224413a95c108a6219c37c85bb13fa09fe34f885884eb224411a86b107ce0f94362838c836f013406788a710ce06da115c089046a0e4c195827b038e05f40ac81b905d6114c2cf875f0456149c291892706de2162115c275114e219c036859f0ebe08d435883e707c20f9437d865b0d8a1b243078681045612642e386a48373114c22382350656167c3af854900da0f8c50389351352149c17081b925920ee44aa83830ace26544fc8faf14321004aba8f1a8373203c43380cf036f1bec32d86c9045505660e3817d00da022411a839306561ac403483e707ca0f8c0ac827f13520a6c17082b513761b84813869f14220cec1dc880d037206dc4c3897106b6080c2ec92c5132a28640c3895514de244a19dc39300d20e140bb8954856b0e0436682b514220cec2dd86f886770b84a1d88bc856b08d41f383e107ca1a7ca54868084ff071c0be806d011208d41c9832b05d61aec0ac81c702fa01b4044823507260cac35883e707c20f94453886706761a7c34086c50df61474258422ba4a24024a814159838e05f40368089046a0e4c195859f0ebe0f9c1f2827f07d60ad4352815904562f9c813852304ea29a41a942b5872605f413f8089046a0cac03482b5117622a41ab80cd009a061c4894357934226a41758274856b022411a83930656071c13f8f3d056a196c3078cf685df17944d242b58a460bbc503427f811227bc79e85e513d505f60e38089046a0e4c195817d04fe0ad40ac836b13de0bac34186bb114a22bc3fc87970f9e0d4c370835686d70224115868705d61aec45288a7115e1fe443387970f9e3efc1a986c506af0d5c96292c90ac90d4e4d983eb136d0ad635883e707ca1a8c813868106a61b1428e82b505d62dfa15ac3530a3a284434586fb074622d213fc17d011208d41c9832b0b3e1d7c22984470a9209fc115835313dd09fe044817d0509)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6666a85f885af0c54129820c85971c7c16582130e550b2e9df883d297d07ce9f181f2857f3fb489b422b886643741158a82856f50ac95d42b5913e16d4ab942a1aa0a4ccc381905b0a890a7e20c8cf8801f003c21f91168537109458e428d883e030437a8469090220f483c801f22b50a2e24f852c848f0ab4123428986861bc42be8f24850b52a4a5541c98b6a07a40e4427f8272327a13dc4ff0aee14ba13ac6f5082e20c2124c7b10fb641c2123c1e92576325c41e80052b3d08ae25782b88413182463c41e1908a4ada0ecc13b2261072e37a861d0fda32620e4c62103860ce413441c785720854ae641c5842a55620dcc4fb022e13e20dbc7a5107a172a0cbc5cd1d1905fe0a0831929cd05f6304821082cf02a466d41598d460bd415b413d8e261184a12821323021534091c4571759045e34f911e81e3029452640e7884a121206fc0bd1db1036e4908ee1084e36aa067c019074a076205ac75d2041024645d88b5115241cc35d82bb0d5102362108f6281171a4c25793ce81134c6c81b8ab680e30394041406f80ee148498c406d80924b4423b823f0b8a1052034c319028252ec1084063a1de0fe200cc1c7003100961e78784804741ec041401f8446320200cc0250046024400f806300321ddc3ba80e6803300941f383e3003217640f187c1011a00640f183e707c617643e08063004605640484063803e009400c80690516008c048876b0eca1da408b806303f1007e01283e707c600642ec81e300da008c048806907c20f9496f841f00c6007c3b587650ed21d7c3e084fb069a1a7c3b0902702fa0dd4785401f804a01a400c828b0ca601bc0118091004a007c3b6845508a608d41f083e300da107c69086bd22021b943bb8019088e18ec0388355284101c601183e307c234841f385d903c601c434b8f0a80e324442f08a1b134a0ce46ea406f9f9e007e1f08019004a078c1f383e30bb21f04011806925be018c14582b50121006600c806f003e01c42f88ec5143101c60bf897080df0f8c00f93f30455007e1f1896113be3b142f689db27e6276200cc025004602443bb80df0eea039c1f08019003e0f8c96f810100e101b603680250caa01bc01183e11a520f8c7a18025046a024403483e700b218ac3808f550baa17444ed8a0d14364b7c11585ef0d161ddc06f896b1392022c031890f05d2204c193833928422692037c3e1004601b476a83e31e86009404883e71eaa17542e889db130601bc4b585f104ba28643bb89c880df0f8c01183e11e860244012806f00b23d542e883e70baa01a44ed92df00c6243c69482350e02111c22a863b0b921a7c35089eb019a2692037c3e1004601b476a860f07c2171c2da8ec080db0f8c01183e11e86009404883e70c9a059c7aa85d500b217442da8a0c80cf089c04140658d6a2f7a012c9dd07c20f8c96f80a900d1008e03480890046009403381b6804b06e413f40238046065c1f383e30baa283c8258a1680470224032802309c606da011c0cf00de019406f86af046a065c04481230e8a1af488086c50046009403689f313d2258c4f889c1124e1a2c17380da80db01bc0368023004a02240918065046a1abc0db86bd22021b1406f84d70e8a0b5c34680b5138627ec49482e901b70cfc56040b5804a008c11a80650d5e02240378123036e0f841f186bd22021b1421a804f09ae01b43ba80df0e8a02d44e887630c2d02d61748a950f721eec15f886712720cfc7df4025811201bc09180650eea008c6ce806c80470224037812307ce0f8c03280df0eea036c01185d512a2286c50e89eb171e27fa011c089036e019426b806f02461dd406f8453088e150c22a82350d5e1af488086e501b6008c00f806d01e603c436080cf032e00942e781cb016a18ec1ad820303c20b741908150816b01a41f083e3011206dc21a80b50ca5036e0bb8068819f071413f408b942a178450e406d811201bc09180650eea037c0cb8745036e13bc26b84e3122a242c48b890d1212241c3468523057e1b1c45a85b30ded01960cb806907c20f8c03681c5086a0194124806f032e0a8403681c503923cf406d806d032e033c265808a819f01bc2b9806d07c20f8c21a804f00d2019409e808902461dfc0678197048d033e044806f02461d140678aa7115a0c9c197833f0f2a2a5436c89b51252252c37092c4827b065c044820881b701b403483e107c610d4032806f0112048c3bf8499027a13d402781970e8a09d42b980db115a5114123c24712e1036e4388795011201bc091874507ca0f8c07c80db01ba127c263894d0a9e15fa13ac06d00d20f841f1843500ca065c124c913121a17b447e420992e60a1451441c9811201bc2cb8122832f0224037812307ce0f847e785c900da1a7c35081c90f0a13ac0cb41c99f9e01b420b83e707c2172435085c70b560224037812307c618ac0be81c910e608241ba91b716e10826a4b80c683933f3c0368069011201bc09183e107ce172434f83e3086a01942c584f50986199433686a1038a0c1c3bf8739027a113489540cf811201bc09187450d06167435d82eb120501be1f383e1019e01bc34f85c880df01a40c6827b0b3601bc3bb806d039207143b582091e7a0922104c1c908a60224223854904120f8c13d859b00de1ddc03681c908a61dac22680cf099615a47ba95291f11) (ReplayFast.packedGroup 6 0x46920e4c08d036a54a445b8e3e8123024415a85b5039209140da808d0156363a122c89f1086224c41e907908d217442fe8c970aae541c69995e10c8a00ec37583910d521f9c12242b5839206d40468d7f036a0234a9188b71c2d072644f88430f1e427441e87db20f216d420f81e9043207242fc8263056a33541344091836a02340488e5d2a52152a048c1b5011a548c048844d889a397a048c89f10861e3c449883d20f220ec2da841f08d217442fe8c972466541c2f985570c8a536411186830d9e1d1c04886fa889b11347204557913e20ec41188431126107c23485d10bfa325c20186450aae53622aace1d22b2385a2a5cd8d22b238fa24dc597250d0b2e2c88ec6836b49fc0da41c18e2e38ba0dac1b50596107c1b981c108d2024c0558df11bf64a746fb8577256e420441e82210f4a37142aa807c82eb05d495b41b5836a0fa4165808d263a126a0dac2cb038211a420f935b06e6299c2a581b51b51152e234841f26b6107c77d8edd1e564734a4e8f0085970b2c255845b22b2107c0e0857f24da0884734812701ca143c2a5871f1b8915fe8ac83731bf50b2e165841f038211a47f180ab1ba50b2e20f8373012611a4165915908b612ac44f926b107a084c10b82210f4a31ec6d980c100fa1c7c0938c5b0a950b2e0e082ca8ae73b6c0a38e708597107c1b9926d042e088453380c105963b720e0c41f257611a464b926b042620f43d2807d00624acc2e8808d07fe52341b991f326ee070424d80ad2b76039224dd1f300fa126c45b8a52893747cc4668ed6838315cc24d81c1015602b421a8db9153e0e3467290368ae7164c060857322b212ac65d8db28ae7164c6d48edb224e33422b7c24b045a18246864567817204ac06b453b845a14ea2b2cfcd0f7d158e0a68cc48aab42bc072454d846e4be22a0d10501c914ee05692271d1a092c00e8295013a02641e5949902be1bca06cc2ad026a0362295c225044200fa290c0e5295d13c613c80e4836b1064234872b0f8e528c58e82130442049c2d581b5093203049f5958d1b5e04c46218d928597106416544ef820603f489544e784ca502426ac32f11f5126e91e80e488b3221c0b3444da2b2363a1f2c57727a613fc41e88570a5a14ac09c86e71fe236021f1c25302d2059a1f0c8b71b1d07b60f694d2874704ecacb4353847a29da16cd1a507e90a362bd8ed8811b107c046427f89fe15dc79293d2811b39f4046424983d213aa059c49f04fd0236046824901660a34053860f017a56d4738428d814e0234ada828c81670234231814b18fe0234ada808d228a02cc307807904920d4c28282d886a7183c05e860f07b63b74a8783a285b334dc06f42b78b262252059c08d2b6a02341ff814b228a10d414680b3056e04ac51e42b79ae2343c01f428d8492299c24d808c84930234ada808d228a0ffc21a825503f202941f2422b82562912104c609283a08220e3c637037b18ec38a8656811b08ac45b822b230e06f4115808d01e249fc00f83e31b5d02361159187045600b40de808d1d6a12e47438e77005a18241198fab03f238940e3408d845600b422f81bd017209246f78ef901e200fc095808c8493114c115408d83ce023410a8248845711a422681bd1d2608ac146848110760f6c7958f592a4e3d72146c0af005249747ad422b837a113493f8dcc837b029c0de41fd8f8a0d4a0dec44d037a07f4738845f05b239ec93f8d9309ce0a320fec1bd089a0b640fe82b7015e293411580c0856f0f6c76d82b71db907f60fc83e1014a03c48088fff0182194c1568a651512445415c86a103f90b6622981bd089a476c1f041bd889a227c41e884320f21f6c84e84ef08b2135416c81bc89cf08bc3c842d9913e20f43d887db08be00a40f484eb10861e3c84e80af149a0f9c01f826904c616d416c82b4837b3a5c10c85b5039207a47e181bd1d02098c2fd84e689ab227c41e87c52142054c421909d03d200a405793e107ce098c11f816688b351cc44f8843213a20f43ed907909aa11646d082190b6a07a47e181c904c606f42fd8d9509cf08fc0d38d0088b3227c41e87b10fb6117c01680b903d204b427380f108b113be22691db08a61352275c139042a0ab475c84e7842a0ab483844d583f251cc6cb889f025a0ffc21a883f209e07a40468a5f15f602145aa8215029236e2115c2ad045512e60a4908e890b0ae425786a10d9511661ed803f056e51cc6e24249855a09243ce4455858a0ac2229c02d014a4972226c4691fc5111e21a8a5e887f08cc30485292bed101e11986090a5231e2200d2b1255e2d621f3c21918bd0f960f48a5e87c7227c93f883d108636fc83c87db213a07221f0d27f1b510ef6a5092b687771bd4a659518876f144c17243a3817a22746d4425784ae2f6a1ccc4fd22f1051e2878146872716ac1c6c6090462563a0a3c1470d8507060e08dd087031c4c596929486df142423c82e486d71d2c565435d8e324d821adc2f3056107060558eda8017002c0e0435787d216cc2e3843515390d56111954e86a7169c106434188ca18247ee433d842a0ab4378834a867701e49344335884a481a195c2ef0a35006600c8cd881df006407741bf803206fa191c01922c90c8600c90d2862b006479442ef80321b5a175c019247d0b9e00c8fde85cb006422c40278032009a170c47914ad)) (q (ReplayFast.packedGroup 6 0x95c5bc44f781ca13da3bcce291d0604c478d450782d6141a3bbcb3b07620ca461090350e92308a199cc2116420ccc60044f79c8e04b4703432987620ca2246c6b10dbe1a04248848d09ed124e24980ee8eeb34447b947719ee6393c7a686991f0109b61368771182e30423b8cc31185e1d1c616429996ea505414c40ef81de131a399cc530e6631523b4cbb90e921d4c5db47679e9e15e47a847638aee399a3b0c7610af215f477747619dee15ec776475f958e2b2c3a38ac88ebb315c62a874b18291cfe54c836b15911cde360908c8e671d1c62b47318e622a6221ec43d018d1cc6563874f15951cae5648ac70eaa2a62194cc0117d20cc461040eb96422c7c1948b1a804f03ac013472996422c1412d8b108e3b2ee451f8b9a851b0a340b1471b8092500a388cbe517fa0ca4605458b818e560c2c58e5089c339442708e528c5f18bc17790488e1f315c629874f18290dee1bd837905e640aa386c12b1ce919b62dc866c8e1710a48e144b9805a12e2382c5b903ce08546754247848e4ada268c04904fa134420a4703846652e2380c13929c51bfe02491f48df73fe4582823f23751be62dc92648dcb07bc53246e1876215ec86546cf8a1a142c36746d78c2e49aa36ac0170b511b3e9208d5e8d93109c982938a8d8741f496e46bfa15a08fc852447f88d651ec23f46b98262140468b42d988ba0ffc28c82d88ab712cc2ad46ab8462117418d94610d4f005c1fb46a58272565a351c23f21e91a86215935a8d3741f486d430588d60c120f0d5d50856078217ac2f503ed1a6623587f28d2f105c95b46938b72109445c468781524b42341d4b323e519b62c384888ccb11aca57465d884a4aaa31ec5790c79196e10d959a8cb31eac3f082828cab16e421294911825190e07292768c7b13fc775463784361fca314c13b295d101e1568135080d185e1108217018112a601584330952352230ac10125d9091e41e8857048d17c627f8139177517be38f839c8bd3108c6c345e1a9fa38e22efc45d05721a8c2e093808bb30ab414187df01ad170e0f4821503e116f620b891c8b5b140409893068b4f1d3c5a044079d72035a047c4650466101c09f808e880f1194203459f82720ec437890ff0b374bbc19e458b826638222c3cfdb050515fe72982098296118411981b1002e08222abc213043650740634447a5be111a2aac3092935152e0a480c68a4f4bbc1a444e18af2396225ad2df240d12562d5828288d31f6c141444d8cf2199c25843ff8a2e0b921f2c1e901810f860f581e91b590ef623286cb17561a6c17787248187009c24a80c2876f006c08e4391893e106c97891c2838316440e0438b843628c218ec21f0cb90b86381921a848f15dca7d41db84b21d6a0e6c597024e067a0dad5451cc90416280954a81ab050418e81208123181c1db408d84861cc43254039a4fe06d404682470122183c04981051b164a7406a81b5011a091c6bf889f1076208c421878f107a1f140f481f9020a362c23c80912a52360c63b860f0126107c1ff8d8f0ba2325c20185f7006200ec01c860923d214546be90a1226e054c1c580a104a640cc27781cd15a5041612380d50122041420f854f036a02341ff8d8f0ba2325c0568031000214eca6f83bd1d1a092c326874103b629fc3208ac4820b091c04681b52a52360c0da808d048e35fc0f481f9083e035495b883b1046210c3c7883d0fb615dc048845d18e231d41ed8d8f0ba2325c2018b590bee001400084b3096a16ac2d685b70582182441a8799117622941f28499020a363c2a78d910cae1cbc31990531765041635b860f0e8a165c226804d09ea2e745b387150209091e12383e1005602443078093036a02341ff8433039235249f984a9072233041708e648723024401584331a9212640e485ab01aa107c2e88c97257630e4001883d108618ac31487b10f1e2f0c61d8b59072206cc29380d687c3091c0da808d2a523cac71e424781aa02441f08246889b1be4026821503750f86015841f256e210c3c78577036a02341ff8433039235242d593f307c20e46219841f0ba2325c5ac8c290062078c2708e2a848f107c06a92b71076208c421878f112620f43ed8577048e02443078093036a023423483db1942329c6528e410156174464b84031c2e0014000803b007212d40f483bd05822d642fb85ff0b6e20d43cc8663117622941c88e430e5e1ae432582430fed0e4630480ab0e8a01342ce86bb03760b7c109821514860b5c672870b0e2a3f340fb8ad8856b49041fa4247988a473206ac1b5011a03546c48c770122183c0498d8f0ba252346c184ab048e02b42c98cbb253a36046c582ad268e36442bd872f15662a1455c887f0561091e04680d5036a363c6c480911afe07e40f483211b16091c6c886570af6164c5cc424781aa02340da8d89291a360c255809118ee183c049841f0e261cd462d82130462091c6c040d5815603520e4c45d221903560da808d113e20f440c91cd089a3cac06a8e5b22b238f206ac89f10861e3c04681b5107a20648e6855503d22d6441d8823083e100c3568c97000600042e888930f6211a41ed82c1096a035405487450af61cbc32b864b15962ad411f936902cd03562db85ad116e328470b88370f3207a442688a50bee1294026859d01a902460da808d012207246c642458c16) (q (ReplayFast.packedGroup 6 0x396a1a1c42f01ce0dfc45f842f17420d0c706437f87623e7c75e857d0de204cc280859b0a5d0d0e2808288865301ac0c580e7117e14ec70f41e58a763b62073c42f0e8a01ec5d081e50762086c01c80830f561e9484e883d04ca08fc15980e718ca0d0c9e584271eea1a1c6f942b3a1364e247ac41e5885e038c0f2853b1ded09c629d8e7883cb11b4314418b80d6337c0c58e5b1c7a399466f8e0d0afa0d0c7d1883c831701ac0c581e508da09c42be8eb326f2101441e427188da14820f2cf9f1d7a15f42808eea81cf039c7cf418ba1361f9a071c53b1e0101ae035818b01c61d1463e80c705661c4439780e30316031c1d88c23018e0ab41ad8bfe812f414c16295b3065101ae0c580e3012e01ac388872f03ca22fc72841e5818e15e4a0788cb10ae2e94acb409780d6038c388889919be1d14270872f0c1208c416b874118ae07946e38b4080d71c440c580e30e5e1d1403d837f0ab6031c1d8865b0436566c2c582b302be355c063821b04aa308c5ec82c70d5a3dac8f18de3007a02a44198167148e080c1388fcd012e005403546ad826a1ab22c5c55b018e0ec439787450b160ace3a091b72ac61cec82982c50cce0acc194458b80f6162c5a087899846063456543b387661ab65a08c2302f206343c3455b8e5e1d14304823105ae1d041d1c21717b10dfe388818b01c61cbc7a7876706fe031ca0783a310ae232a1bfc0e306fe22640988e9086ff1c4439787450c1208c416b87411682315c0f2c18f1595062e071818b0a76156c071818b0e221cbc3a28c7d018e07940a18c61074204d45a041e58a76038c388818b1daa079463e80c71dc239d48e7887c83cb1184397874508ee31f4063860905ce1434287873b1cea04bc5a08537055a2254319418b81c614ec1bf80e30a763bb4438807b01c6079429d8ee11dda1d8476a87110e5e1d1419386090462226416b8e750e8204c462b8b4103162bac3df841d11391926a6485051d510796071871103ca1ab43b08eed06fe13fc07187110e5e1d1432485fb0f121e5406347898462226416b8e750e8204c462b93d91681192603b84ff07b211dc23987f5111a4eac3248e75047e1bfa356c0490e5e1d14a6f874111ad156e70d8e7d04110ece3a0943502d240e21bfc8bf1c350796071853b1da9038e388872f0e8a15ec46e81e511aa1d048db873b286a0b541bf81690cf21b1481c84c70b26038a14ec477009215ec239872f108620ec68a8893108e173c8b184150882156a0f2c8e311ba1c443a288d50e8246dc77e9053286a22ec0b4903903ca15ec3978039279637644218861281e38d46dd40e38e8a227c6038be1169a31241d883b3053a090435680e30f1107962398427292e16ac3e081e491ab238c46e87110af61cbc47288d50e5e15ec62b88d911ce00e45658dbb03320ec461148e78e5e15ec62b88d908e6337c01c8d2b1b09236646c93ca91cb315c239804f084e4e2c62088d90869238e46e87110af611cc3a288e708c223943a091b71dfa558c8299435058a05a431990390072238c8bb83291e15238e66f88e291cf23742bd871108e61cbc3a288e50e8250d40b4903900723d149c4884310c2503c71a8f0a91cb2374388857b0e5e315c2398039159602949e588d911c734ac71b489d82f606445a78c23070a037444e48dd8caa1d14388872f0af614ec46e8741286a05a481c88e180723b4a46ecc5708e600e42418ed311b334542e784d091af02b456548bb815222ea46ac0a9159523465388bd891771d04a1a816919b51c4645d88d111aa1c4445f8e568e23031c10a83b10e22118446b90d91bd1235e063813526ee0ab43d587a7068a201c8688309069631843738eaf213202e40a980d721ae12642278c3691ab234463e87ff11a23d547c684ff1f1a337c7758e5691a322ec2bd846b1a56195445f8e40919338cc72f86f104ff04e413f48c3827609fa45dc8bb0a763bca45fc0a5011d22ee32a853b1db922d69bb8ff5195522be3a094351c69196e6aa865b196522b610a842703ce330c13448a7830644f21a0c465046618241a086391cfe1b6c82448a38ea21d241a5489f98ae558c60a489d85d240ea44cc2310c124c5a44ad20b17fd224615693771f8a070a43fc4610e3e053411b94ef23211e56378879490e321340634859a36e50d473f484fa0a6315a314c57d0c511f9e3f393dd1eb11c463888f8c909b04ec3788c26908b063c41848378a023faa41acb7d202a2eca418cbc903672fc40d98b988117022c5ba481388ba08dca41455998ae2d342ac8c488e4b1c3c39287590ea231b2392c70f18461d3460f43598db60d64392480f981e30fc3a78c40901b2cf43a68b408fff3e342bc8f928ff3120c41e88570a42397c7328e11025a09ea3f3c57d0af63d622d3cb3d0b4e2c82388d59b1f25096e5328a9904b62a02199c71106651f965548b3c8fbf2a44564833115111f3e3a0873b058a199c83047c789a613a420747c1888a57c23dfceed03a25324a714471897a141a046c47301190e062c8838085b711c416d47b780f21eda283c4790a0d124e00a8492811f324c04742e18a1a0b8208bc6b5022d134623b84d086bb11841ae408b8866022a3ddc46d28150c6eac2831a8f7340cc9fb45038b1a140a3dbc3d923151e663a28b2a8f2b04ec8ce477b8cd219dc392425796be) (ReplayFast.packedGroup 6 0x13747d940f982ce1d140429053024201ac0fb81850e5e2b2c0c7819516822bac2c980f90bbe06ce0648bfe81f31d148298199184603e40fc81b307620f9441a418583ee059c04286e70242164c0c2861704ed07de0b38745010a414c37381210af601ac22e871f0e1207dc3978acb036603e40cc818f032a169c6118aeb01922ffc1b688d104b209745f1883503a60bd20fbc03908d6183c049845d065208240fb84330d6a1acca8d8d5284130a04268804908ee10b437f840f1ffa13241fa4167824215ec0738ab50e5e059c0c9c0af03f22e640f481eb1b69059e2bd80e70e5e2ad401c8745010a414c090846b00d6064c14391590e8a059c1048c530e4a16fc8038c4d0bda2e62143c06b0af611ac09080850e8a414c01c8ab501ce1cbc0c986e708d609dc30b941284131d140b38c530e4a0b1c80385d71732179c62741938c1e024c3a2870903261abc0b381f7895249040e441938e4a0da41b18193165e2fc40648ae282cf415c1408b99085a07a41968c2a810b15ec104872f01ce048401c833702ce01ac1a1845d0e8a09cc3a091b71dfa558c53882d3058a18cc143808522ee07dc19983e516fa2ebc3aa8bb082cf164c035845d0e8a20140d982730e8246dcab1873b286a4da416982c5050e1b7c0b3903903ea46d48bb818f29ce0ccc3bc8b06866f15ec104872f01ce1d140d988af04e5022e3a280e701c61cb40458732850f1d1439587cf0e7d0826035857b066e0824143859300d61d141a18273286a0d021a1c4df09d24e6219bc06b09720a1a196c42b1b690a663a28c5501ce038c3a3815918a50a1e01c812108d615ec035845d0e8a082445b8281085a4e3c23b84d303ca09ca140cee91bbe1a8472642739e6e06643af420988ba1d1462a80e701c62ad43a3872d0302314c2ac84bb16ea135c2e083f482b312ec5ba85c129ad0486090872f0af60562073c74501cd056612a874502b208248298acb0b2603e60cc8c23031e2d043a280f9066e0cb45ff8c0d0d3a0d62104c1590e8a06cc1049563015a1caa104cacb03323cda0d9c7cf112e13b426f8bff15d6033462341598e8a0824427815881c71d140714121845a04820c2c46b0af6504c46441598e8a2ad414080e381c61d72090c06b02b215ec30780930242164c22e874514e20c5c38c8bc9156a47fc2df81850786414414381b2830b2ad43a2870f0d5e225c82b912f108a4352090c06b02b246e422e874514e20c5c373827723fe11742bd83170e8a09cc2e0862f2092061422786db024109de72f827f1c6504863328127024253920c2c7450306061414c873084e71d1455a91ff20921b6c73f827704e61c3c44b8830862f1174a41415980d60c5c12a832708ba1d1411b8a7107961cbc2bd8209159603e6611818f032a060c5a08aeb169e0ba41c280dd076a20443de80f90192032c5ff8c4705f213740ac880f00aa20d218bc46b0af60d0c035860f012646e41a38cc1062d0d1e307809310fe4f746b78316868701ac8dc887f0af6204c373832988d61fe217ec5c116e90ace2139496852357fc03e40978e8a025a138d4c50f0d08263a2889f18ae0eac82994350ba63a2c148409798461d048db8efd012d079677e873b0dbe0b920c5c46b1a6903ae23b80490e5e11ac2bd883b053a3454423823f0b9e40e42b0841481cf315cab1905301c71f3c2e9406b8e8a01ac07380e31ab63d4429d8eef01d6050c2878e7d18c2057472983a118fa10bc1d8813516420b1c1ca83d7219e0bfc17e880d0fca2b3c29c8b2e81d715fc7558eef18fa10bc1d8821b025e020c3d587a30f4e42747e5881b27fe379407591cd1ed903ae05484770f0e0b9c0a984fd23c9038e073846100d6038c73e80eb0cde38f4194859325ee4a5a075c0e701c6318403587450742051c217814308c204d45a08593252e2cbc2568751101a2dd459040e381ce01ac0718c7d085e062c07581e5041238341388e490832332a138c745085e0ec413888bb0152182423b878705ce1094159812b08622c92159c4610e8a4f6429b81791e6e18e460a91150eed09c64568d8a83cb22fc71e40eb9cca03ac75e418b80d6039c0718c7d085e14ec70f8e7901d702940a5822a81c701ac0c5842f01c60ec410d803901d601fc3d587a5213a20f4132823f29023af47bf812f009211dc81e91bb164103ae01c842f04360ec43a2909b1d2a3d1c097804908ee0ecc04187ab1a5622d44038749114608fc1a382a9207a46ec18480ea81c710bc0f280e304e20acc0558e791a3e21f2159c53b1b6109c621392bb107a09c43d2887c831731f4073c06b01ce39f40c58f891ca6310c217813b0a763bbc1d8821b01061eac403833c8317039c73e806b03160acc72d8e65254e0ca60af8e7d0832109c7248f2d1b150c5e0af80ad079615341268aa303350ace03580e70316057c159842f062e42ec29d8ef7043600e470a8f751e5a37b218bc57d0de204ec314843923390ace62180e6831739f471e8f59113210bc09b818b1db2501483e82b2831739f471e80ab21062282073c06b01ce3d447c48eab2992062c45f8e5283173e240c5842f02661bc429d8eef0436020c18b87a883173e243a28cdf1ca604c429d8eef0c1208c416b87410316085c0418bd90f521d2418b418b99be394c29d8eef042e5792073c06b0316039c1948343117e)))) (q (q (ReplayFast.packedGroup 6 0x9f49c784b3098a03a4143947f03be0c9c129888725260f240fc81e9170a2b545be842b206103a6070808b001211ac074416780120384045846b0aee03a672e86a11bdd03860b380e101d1059e07495b502cd08060a585710426105c1f984810fa60c7a0b3c0090072022c074820103f203c4196857727a620f442b90790fb607ec1f28dbb0432059c0f0432d80723764194c0a50dc90c7e36591490a8d080612480e88187012423b802d08be029473e8fff25a21e1c10281650402030c17241fbaafa07ec1dd40e9916e03a213bce4f0b2a391a0b3c5b528e103a6004808b02ce03a413b43178b6a498a13bcd91043200e4727842d062e398491e8d5f1c2616ac28282771cd90c5e6c881e7043200e4727846b0aee4f4c421883b213a211c131823f050d03a600481670072022c23580e90d423782074c21f02ce0024045846b01d247cc69587ab1be642246af85ab246637fa074c46b01d10a1e9c78c632071059e004808b050e07e42cb8317007211ac0b38417090220f43d291f303f2391c0f48bdc850f022c00481f9050e0c5e2559355047a08640f48b5c850f10b42cb828703f207a45c28b990aee10ac6c4428783f2110c7128b85085657146f8427f8dea09fa0b3c46b0072059c01c846b0aee30ac21593dd1b09059e6ec8e4701d3087cad640e1814603a2004c0e10012059c9338879024e052475680c7017208ee21990dd1f6612642d585d882cf03840048f9902423dbc6f38d3d1f2d0486016845f012f10b47d993990d3e025a070c00902423e2c07080091f3204847c581671ede395410b911b0f3e1e7409387a5247a07047568d79018d059e72a84ab247a357c9aa8ead0b56031c32c8d788243395409088b71ede085c8f08de6824331cc72a82171bce079c0fc804908ee379c72a8ff90df608fc09886ff1d5903868ac8de6812f53a451c8096809746dc1bb4009801222dc1f081f9011610b4070945d1f664e6487786710cfe16841998ab70b2e1b04266831f172a104c2a9855100962d1c1d3812081c322dc1f081f904322d7411e80e1095648f40a69355160a039472c40e1916e00240708e592b8a3e6a070c3e103f210b410c8b5d047a0c9c2cb83cf063e2df40708329172211dc024827d022a08ec98d40e1843239446f185831ff216d443a83830ce61e5c17483b8801322dc1f081f900120a1c0b3851d0296517407084ab0b2638bc20b85ab17220c7c373858325ce188443788851152212434785f882cf0f840fc8167062e3dac07880c7203a0cb2199cf8f01e2031c393832d8dea2ec20b3c1f907c203c4063832d095e059a196c0c707c207e4365901d17621bd46f18d2f1f19002645b83e103f208645ae823d001212ac9aa832c801322dc10c8009065b39646f583d11ee5002645b81f907c208645ae823d0b2e0c7c0048e451ca217a41948317170a0fcc5c84009916e07e41f08219011625b400443298a4a148c582837117610026439800928d657147b840099bc637a42da84ff0011076609d93df03b100962ca871700490c7e0fc83e11731025e23b8049271e09f408a84c9099e168404b81b8837f117c80640e988664374808802d007a2c8caf38fd3260206fc07481dc862f16d49a942fda916105217ac1ef03f22992143c213043a152c2b8427788e6079c0078009a46657d4004888484130c7c1d440218042124a045c20901be022c10488b71dfe36c421581f903d62e142168ee51a5e3c02104c277041209dc143825d83d2097213bc287011609dc6fa842b03de00e47be81f9085a2e1213bc277050e0bbe05281c88533425c750427781160a1c0fc81e904ee10b45c2842b1b1657146fb42778072376c2158276850f22dc10488b70503171c2da80a9157909de01c83731c9109762e381f91665096621681ef085642f2124c42d1f664e6413e823b8b4243ba103c207040653741724209817a3d820fbcc5d1abd07260fc8d0683271a6c84540f9aafa4a040e1409785de13243be86dd091a0b92045c08b01f23e44ada80971f25061638b839c82cf0ae453140f99f26022c7c48eef1f2203e422f802d02ce10bcaa8888521a21f74124416788be3e44777821903d208bc5ae879103f10566216938e81f33e4404bd5c51ca5022e05e8f50810b021403587450a76022c04b872f01f2414c8ac812183f20f845d940f98e8a039c035845d02b21cec36f95c6812f022c3a2853b010a01ac6b08d631de6025c8ac84ab1bd232ec09081ef03f2031c8298bb30762038e3a68b7d05ee2eba04bcef30e8a01ac14c871f018e0ec460a91591bd2401c0f78b9881171d1429d808500d6022c39780e70ec215e40719053012e46ac07c40978e8a414c035845d0c6208c40e480c71bc60ec40f78097200e2eca07cc74507461382071c76101f201ac22e87450462031c1d880972ac631bc30487530c660bf4636408b8e8a14ec042806b1de63e343ff84ff0116038c72b81670c4e18c411d83bd0d963ecc3bd840909c63e9c629416780d6064c7ff40e38dce1ffc7c682171fd5022e3a280e70e5a3bcc0358c5502ce038c04587330de237a425d80c703de07e41b28a5482cf18d42e0845d0e8a29c40718b750e6505663a28c6f0eae1d4c611815918d9048622e93bb29ad03e618b806a810b0214035816701f204843188fff031e15c2090c02d1cde) (q (ReplayFast.packedGroup 6 0x106c66540418202012c020808b88c2165c34a83cf029a143492d95b08083165c02584610e26521c596860f01163b5480c8f551e8614f494a85d127e62ce4054803d07c652a43a181e92b6201045d4408b818e165c2308713290e03fc70d8ee10e1a106caf6808a81ff031c2cb8713165a03fca7e8cb31cae391494a85d10b560a0c0f487e281ff165c2308713290e2cb408080e50436022c20b9511252a16ac054803d1ad616f424c854309f6113ca77826b0139022e38984612302048c90a404b8b2e0404307804b011603fc1e787150f0a1e0435e86c1027e406471c8f511d22192405481a302a642340909096827f04fca7e8e511c1202a476f413f820202a40d1815302d205949548679205a131c25884f3082e481c5e681218426339207fc0c702a203fc76a8e391ea23a4410d80a922a6426207fc151018e02a40ce8153024203fc7708eed1d3639d2090d4fd1ca2491c70440ff818e086c5e695dd1f423db2025c597020203fc1e781410e2a012c0b340ff818e03fc7778f511ca63db47c4821b2bb903fe06385970202183c07f8ed520323d5471c8f4304361744054815f007a20cc0d18099089e0f4c8198bcf04065434694888681ff10f42cb81010152057c01e8833034602641e980ff0242386c7708eed09fe0e4468e86e704265262090c43d018e04843368e508243113c10d9067242a12642d587c123621dbc10184f50042049207fd1d10b79022e65b8ccf1a52355c6788b2d268633fc09887150932105c063821b20cd01061e9817923a5002604b80090116058c02080248147126414d40419de20104533802d0072465477340419de23be402080a30072048477340a39b663bc42bb846b0d923b6a020c0411de23be476d80a321ca3b9a051c57709fe1064051829f1cf5028e057813f0c2a1c040604025812e00240b18025014503be0a1815f02ba03fc0ce40259de2018401c8ee714ce009444d81868147022c00480971de23be42218e20812f028c0048163011606bc016845f01de165c0df809708d600e477184ab28ba080436541bf81de15dc27f804101e2029406090111ffe1bd409382130a5e21747f390891082553478f8db4835f022c0048163014601840d7822b047633a476b814b014a4b4412881be8477556c077422b811600240b180a301de165c2bb80a5156906fe05287871e2242320d7c0ef017a23820c2c41f084a3b4a077c0ef045603c46d680c1014a44fc8088fff1dda049c09f821309fe39d403c8185085a3b844178ef2830b1bd427f8fb3273216ac24c853110ba422430f85fd1de503be0c28ed5008302bc0df80290b2e040482f84332bce54bc02081af01dd061605781850293052430a4185a1ca3b8420d91451dda08ec06040a3830a022c13f80a30012058c01282a1004a38742bb84ff0b2e28041a14025a6aa00940ea804902290a8600482ef011609fc22196031b5d061613f8009065a0bbc045827f014600240b182a1030a00e46d583051dc50bbe045827f014600240b1834118e60bba1a1ca030946388a177c2ef017a385a1a0c08b0012058c051827f05de0cb601c8e1885df0bbc8ac81d5004a4d54150804302290bbe22195c51df50a8601c846b24b23b4a13fc0091c365714779422b817a3b520eac445089e1a520dcc5b31a15028e0048163011602f411580a303aa030413f81b9044600e470c8061030d06e6030822505de061e22d8595095610b46af806505c208f453b827d0b4245ec150818703710bbe112803908d656b46d5427f88d6385cad78da88457028c8ac8e17044a02a41a941d581463b5470d91591b5a0894060807f0f561f840ea8ee11abe16ac1f0953683ab386c112807f0f46208c9588ef28147075406080a304fe3872051c03908d6030411280a31dae3b8cad68c731b5d075670d80c11dda4ad477940e18f2601fa051c6f51185002600480a3017a03847b481d50686002405180bd01c23da40ea8e7d1d2e052c01f80a5045507561968f5306823a5c7b3803f1c7e04bc0ea80830f4a20f417785cb1ba10bbe05482ee868307540a1803f1c7e04d41a042a18b220a821a1c5950e2e0f3c3c084630d2a052c11791b724e50d0611e8b0c866f04d4785415d8286143c0af815d08b10ccea748d20865b05342ca8717079e0094025c04b0f010bbe44d835280970be4025417581922efa051c0090116038405e8f5b1ed2028c7a985971ba215dc2158ab5014a05d471f40a39ea600e47a484311eb615dc23584ff090620ec42390f901464f7471f4287815e00a49f0866d018d09763938ac881df13ec07784f884773eb442d91c281df122c07741c9807238da074cc351e890386004828104ba002614391590392002407080e9050e00e443c8ea3017202bc526803f24ce049c11d428781d203840458009050e56d401c8f8508d600e47258ddd27ca10ac41e926b0f4a086c03e803f024e0702143c2ef039303a4070808b001211ac01c8f77186a392a074c0e91a2603a40708009085a04846fe842b014a2a82074c0e922b203a42558d5f085a164c0e4827d0b4245ec91784fb030e151a0b3c783237a0e9c0cf40e998e6038400480e902ce022c01f846b090620f43d282871cba0c7e10d807e850f00fca028d8d1cd610ac2168597185503a6004808b08d6059c241883b108e53a40708d5d085a) (ReplayFast.packedGroup 6 0x3d542e887450c1e147408082ad0292075410181f303fe2b745f78bf916322ef42c1862b10de21b45f988a91016219c2db859d0dee2fdc362865f0d8e1b343b284e3269a129460242038572508415882f30cce353a0f9cb6b15ee17548198677269a440a0ddc50507b621f484c933b0f961eac3d187a702ae0c2c2ff87e10f1e208c86881bb0806121c20341d583e601cc0ff8bea82931d14307841703e601cc0ff8bef17f22ef42c1862b10da2fcc43385eb0b6e2fdc37b87650d8e2fea045c17507c602a47958029008208d40ea8f2b015221cc0a48029015e022a0ead4e925a211dc128865703970b9c43d85950e2614341e98743223105260548029015e00a40ba80410cae031c10d84610b2a1c4ca4383e3015200f479582350202039404187a71036052420b83ed23021264227850d26860b2c04e90d70e8609440bc87370efd052608080a900e6078ca4380e526fd03fe156813501a103a60808595086233fc2308713029a0e340ea93c1265902be020814d0c2a195a014c0e9015e00a492e817481d306fc07f81490392052407f8f2b213603a207fc1bf0082195c7958149039642ec07f8e470096397a07fc0a9007203fc30a812726f9072e0df81cb29fa3cac0a482032386206c41f92b700963922101d2ab1cc908062be876283970cd40a4418ba1661dfa0a4c18b015e00a492e81cb1e9e062c7a980410cae052406380f9843a0ab40f485b501f1072e0c590e5005202bc9f080c7042a0a1c7c58f6b0b6607a420d82ad2691062e020818b0e8a195a0c5c04102ea062c7a78e39037e3d5c7aa8f430ba20f6c7958f51015201dc2cb8d271a460404027821703d2455c09b87ab0f461e9c3d490ed0fc2224c3c78fcb1046519416090d11fce02ec04685ff0376105c03981ff03960c9c38a8615046205045e38bd11d22148c06941cba2ae1e9c86887ab0fc2031c0f982ad080e2fbc5de85230c5a2fe20ddc5d10bee17d4201910b00771a1425b80050076198c0dd82ab0fed062e0df818b1cae012c72241bf9e5602a4080804108624b449c7827d00e6570c96c84bf098a195c36086690b2e2a4a0c5c21700fe1e9c40d818b1d0a012c7b5418ba39a3dc20bac6530081037e10d9416808322dc06f80411e5601aa070c1cb0fda1104792847c81bf22dc06f8041051e4514057802927c21d143cc825c81bf03840ba80df1db600e477380412496195477f40df82ea0a3c70b80e100821d1479580df051a08942e385b5189a164c76b8137194505d614080e100820a3c71f80391e92492c0c58f6081c3038401480af27c203840ba8ef10082451477686ed040103860ba8ef11c3608940ba8ef11daa06fc0208e1b040603847764203826e127c37681f10c2616cc9da848883e304dc376915718361ea4220952c837f01040ba8ef1018e1bbc70d822524de3b520bac175005202bc9f08175228a06fc7c580410e8a031c37891450e4e07c2100c0af0e8a09720dfc175015e06fc01493e083e302bc56441bf82ea02bc02091450e8a031c393941882eb1f5c4ae821f03e205d40a68593020202f40548f2b037e3a447a892db0f5d03860a6859301c105d64ae81f1043e01040ba80bd1e561d9c7a78e910dda20da0bac1010082050405e80a91e9e05d40cd41f18082031c147830f1ea906fe054928c82eb1bb40df836720a22b6c0ba8b0c837f2ba45eb8b3f01920d7c5fe40e18b6603820d7c5fd0f6d05260578148830f00e40b3ced31dc639cc9238edf079e03020aec0d70662034e28080b9214244dc29880d301ae0efc17187fd0f7a1b6209fc3c907820b72013c40f27f6009a047c5b3093e186424440419e56002402080af011d04f628084ff1d41048e01c8e4c8243521c072404383d207c2020c8b70086010421881010242048c7218e59015209f403985cf03c61a4a091c4310202164c67f800902c6183c091809308ee02a49688787271e0f8c173807304a2059437e8c7d023647ec17d93630471048e7ca80a925a21e1c13e815f2916054c75885572131048602181211c86399c72c865d1cc104860218163008210c409180a91542109409041239eae3e3c054878702be054c3088eb082433d7c3418f648087002402180408117185c3f940438b2e022c02184610e2610c405492d104fa3ff4402408b879e1c543c287810d7a46dc11892090c69010e218804308ee02a4968878704fa4e3c0af90f304a219d4a5381511e2101060458041024200e47274121801200e43b887751f0e2f5495d889918fa20f4753930f1ef5022e020800910e60484091810101160724074c03901d23d1a091c0090082048438a8597079e1e1436086bd0f0246dc080808b10e64cbc093814126fa53f401c8e471c92460c70341218242238409081c90c1e024c43980391e8e3c2c10d833700fe52bc3d585770fc23d1424a83808243183c04988730202013c0908713070216ac9f98123030a04f470c8e2307de207c40b881b0f1e208c41f813e827b165c09e413f8ba253545ac84030be631a457382ed152a41141cf41238c1e024c1c085ab024653f401c8e290b0e0fba091c59710e6109409e4121824203040c2887300723b947718577093e17c2090c12129fa00e47248e290166391a090c873007203fc9ee85770c6e10ba07fc6371e350106004804102c63d5c7b98f9b0097))) (q (ReplayFast.packedGroup 6 0x31543e382728403080411d8e211e0a038473d423ba8de08ea0dec45d0c1208c48bc886924aa06f2135c231038e182a12ec45d0c0e45ac15a423b88ee1474216827d271e4fec25f822ba2f2341428d92d90dc605f2100c2011c42022c7824201988608020e3d48b1ffa071a100c477009247d4a748061085a09f49c792d91ffa07540ef84c5099a133c0fc866926360ae432b90b3060e221a02ec05d22da029c01c8200843b193457242019b0a536c6ef821d1b3204c41008cbd1bb908061008131015a1404125922703965624a56830902a637846fc8ddb1fca043a100cdbb040202b4125853b295a19346ed884d1bc108760ee8ddf1b0a36ec0fe8201a56a37720fec0ad03e7057c0e541e38072377a0ecc0391b09047e304959c80e7103408f405d80e645b402e41bfa0ca06fa0ddd2d9291606ea0eac45d276106ee68291e8823f11742e0811e836b19dc878419ba34a125c0c3c42d2bdd04f622e842d037501760538061036a022c02e8d2f015a38a4215813d2a82392209ed2b7107a41e41aa405d80c206d42fe808b00ba0f6c056846d253a076409e8e0d25620cec412413d884215dc0c3405d80c206d42fe808b08da10ac65783cb015a183c94e81611c92381c09e8577256e01e454d883d107e001c3e2904f049608a4413829503c6193c02e859701e650320b0c3cb015a057c0cd824d2526537c00d8160836b029c0da808b03aa108494e853b0c9a08040c341d58842061c2bb929d1cc506d6053808b1c96022c21580ad08da4a74724857709fe4adc41d884704963a3429d801d0c9a0264727815325f9047e90983fe81c31b0c2e540b18aee11b49ee407380e602c40ea916d01c2029c0da40e1814e39342bb811f1c2207cc71986f5044604cc07041f380f210841ed84ff0aee11ac1258229256e2a6c41e85fb03f9047e056815f03ba38cc37a82230496027c04c844f0036049408f8309024e0ab4293827a83bb02b40ecc24b045242c20ead16d016200e472691b91f05072e1258e8d003a02620e4c141231102c68b6842b007202b40f581c91d4a4b7435c87a702a6413c05895d525163dfa0e4c039015a057c05895411efd02c60f08031016106fe235857728fd06ee23a840d1de901ce0538072836f15dc3c38153214212743e484b310821a5c9c741978c12441a0c2c5cb107e413c66e407380e606120c3d2b124f253520c2c03901dd05260cb955280e70524039846d007245b478592df273505d62c687c280e701cc0b2c03922da3722039c14902ca00e42e5883d0f4a4b74857807282cb00e48b695c51e91052601c810081c310ac0704101a2da3d2a077d16d1c6d03a60db807c815f45043d1408b836e2332039d16d1d1d010e10d821d1ca9010617c837c802b22dc00a403d88ea0baa014d0a90882076200ac02900863b547958ed9015200540578ed70aee022c080817519be385c76e80410cae4f440c2859729aa066c0d1883d1ce2054c3e29382802b05d405491d90052010c76a8e17008208d40ba808b030a195c2cb80c1015233a401e8f2b1db23b7476985d100e63b5c0778e710202339c6718a43055a06ec84c81d503c6054c8d081a30ed60052039c0c129624ada021c1750152476404580a900e602bc08080430052010432b818527a2066c0c3407380e6022e054878702ca010411a865708ee4b44a7481751e5604040df84310b2e221c173938f04fa1b04788850b0a6a102a039c04100e600a411a8175008603040c281010cae165c7118e19011638740548c9d01de380405c846102563cac70f850507c603a42e88149055a0752045cf2b0166387a039c0290086061401482d10181010e0148e1b00e6022c02181be811701cc0148ee10152010432b93d10c2a106c057814101163bb2039c02901823cac77780a900e611dc3c3883302a6088486041a5a91a388a045cedf1ce901ce01486170b72485c7704043815202ba014c029008208d40548f2b07c6010ca7492d108ee094432b81cb0ca5010e0548029015e00a4039914501160724014914500e6010c714804b1c65010e10a804282930104054803d0ca6118432b87130b2a08d400a91a103c607fc45c85ab03b900560808713007a02a400a8017034a0f4c0a4816502f2221ca7b809c834b11842ca8713290e068c0d2877f02ca1b04271888705c24d340be40438052451403994fd00850776305950503e61dfc1e990e902f2570c0ee41f389c61af49f7414987c600f405490d719b6113c128873509961592074c5950ed61d0c0d182e102a6126485a408b9c72395c72285e1018e16e40f485d10bea11a443b407387c602a47958029228a010411a81750116052484d8039066601cc96884770f0e094432b82e702ca3f3484685950e2603a428690b314861d0c3bf8303249e49aa039c08b029200e419980a91e56426c0ba83e30052010411a8f4b1e8e085c8f98d2b24d61e8c2ba857b082e3d3408080af0e26080c0398f0b01de0ab40ff8e8f215a237c543863f2a8d0526045817507c602a47958029008208d4694814925a211dc3c382510cae0b9c0b2908d0e8a165438980e903d214348fc90b305be031c3a1877f04060c0c1568b6316de13545b041498116085c0ba80a90052010432b81e9015e11842ca8713290e3a440548f2b07c6031c09780c708c2165438994871e86) (q (ReplayFast.packedGroup 6 0x51b20b3c47701d30c8c3c340c180da017405e806d00ba0fa421380e90072029473e8cdf275e39cc0b380c11dd2214c28082808417195c03541c788da11ac78041a588f242943e195530892071a074c06d00ba069407481b7a91a3bea0d2c1a500b903a6b00805c813b01f43d2883d246901b6053806d00ba0274074418780725234726409d87d202b4125822d0c122dec1059227039600740d6809d089e164c0c3871f0de5061e230863b0a8612b42e4418388da11ac7d240e980ba01b4091916d01d209cc01c8f7d1a9611ac2c98279051103a68b680ad084e03a20b2c29d257505260a6847729d20ada091c0612539033e35880ce80db029c03640e98c1e0d5a036c05d084e01b49038039291a5522036c06d00ba03a4091948d0292197473241498072393423b8148824700e48b68e4a81d3523472f4097a91a0172039c46d166101b602e94c7084e01b401c8f171c9901b602e94c7084e3c5c72f85bb293e519c732405d80da03a402e8daf1b52025c0168072812f03a403680391b5636a402e8daf00c2025c0db8db2812f03a40368db52b8a35fa039c039232a36aa036c07301d22384074807300ba3b5c091806d1db611dc0528cdf064643aa036cd371db2183c23b8edd014a39f4875806d1ce2054c25985050aba025a091c07301d23b742368e1700ba3b5c21583730b9656b441e8e030f4a48342b94073824656d409180e900ba00e47718477009200b422f806102ca3be421681871f6601cc013416580723b8c0a3c60f0491048e09180e902ca060c01c8e191dd23b9c236842b27ca49ac41e86170f4a051c8c9807c830753a422d80611abe074421692d1207209f40c181770b4206dc917932c82cb00e40b28e192b8a3ba20b2d46f0856183c3298025045216d40b2422986e6388a0b2d2bb27e2089411d412381d2017477d81231df211b470e80391dc611dc67a80610856172c93582130c2e33948bc81bd1dee03ac0b18715297246d457e412381d20174ae28e1c82030534a3a40e981d204040b2411b80723722080c0a701d245b40f1805d01d245b40918101015a536c22d8b7b051a0a3c08d8b7b049602b422d8da10956164c14393870b560a6c114803e853721f41a887a3000a208ca2d411b8956164c08d428f815a092ca568d8d1b1614ec9138e8d0c9a46dc2e68d910ba215ec397859318a10a36056824b295a2dec6c28ddb1bba36640e5853b0a0a054c3268de129ea1cbc2af91e484ff00e46ee412383c617f401c92711b09040601c8dd881df089c9bd40e9814e0174030812301de00e413f80e91e96172c41e87a500fa0ccc2c984f081d300e40748100843b118423b821c81d302b476690830b26040c861853d01d109fe01c916d1e8903be0778e3a823f1c4c326811e843b142404882e50c0a1614260905b24f61ba2077ce41194e03bc71f859304f2381403c916d1c6e0f6c01b92b1245a2092077cca70bfa087471e859304f2381403c8505105e03ba10ed46704de38dc39682da83830eac9c2412380ba01848b6821d0246116c05681c100724a74439827f2b5e3e0a13fd23d0956164c05682892802105c13f428980723a8ca2c920c8247018410e8123015a116c0e0c593095648f408dccbb0396489c379811b0a85048e0e08122845308a41e5935505190706030821d08b64a742c984ab247a070472581eb051210020e0cd2f03810a262d5828707f9070691e80ad1c92381c0f5824b0512084c1118e29029a0f2c0e0828d8c9e0a52144c5b50bfa3f0c0078c9511010a1e12580ad0026005ca6f8fd5089e11448b78d190a8509fe125845b26e60fdc6db8013002e3f5404c845122de55bc69c42738072392a10ed0bf043a00e47bc842b2b5a172c41e87a500fa0dcc7bb82211e3642bc27b421d9c8e397c10e8e47197207ac20085ab08ba489c746822d0c12005c0d6863b07fa1b6c8d2421d9a5e39720fbd1b706e901b69c784172aca01b20e8c42d03ed06de2559195085a357c2c9849700c90416216845d07ea18eca55840d22d503868db94510e2a0de2058c715043901962df85c109561174032927d2481017602e80e11b5202c401c8dab28de00e46d58e7d1b2636c405281b6816301740708da9007236ac058946f1b6102c66da80b11afd03860e8805d11c201740e880e100723ba473e8e7308a63b9c01c81051dca11e42808ced0a3a018405280f102d6163442994ad01820a240b1825309de4ee2082c57727a620f442b810501e20302070c0391c323ba407080391dd2386413984790a2a45e477392b5220a0302139c0391dd200e4772857708da4f7470c40e181c239ca0e8c1d100ba09cc9d7827e85030a240b1427f9db213fc2bb8edd08ee0124052878704fe3b6c2fe888f0e5e025e329809684ff029466f832284e7074402e8edd08da09cc76c85cb1086224c281427383a201741828e1683a301740e841b788d606da11dce2301d6387a100c02d004d071e11881c683a3030c100823b28de183c3298477009253a428e8061004a1d142be86ed04e60744a1a842d04fa4e3c96c81df098a19a433b813f0e4231543e38f3683a311dc02491bb27ae074459742738a3a2abc3938c5527b22cfa11dc20128de11dc02491f50c1e194c28e80250e8a15f4376943504761c9c23b804923ea05fc28c87212b962bf211dc4770092) (ReplayFast.packedGroup 6 0x221c07982b90eda0c1a051c06d00ba0954024860908ee47a40fc94e908ba10b413e938f170a2d549fd8491098a195c315822b07ea1bfc2578115099e094444382b921660c1a01ec60929d211dc8f486cf08ee53a4036805d04aa00f404dc1bd04623394304847723d2310c68285d715f900f6036805d04aa012423b81f903de00f404d846b217610bc856842b027608fc8dd842d15f500f6304847723d253a422e806d00ba0954852803d1e7e4954288823f04a61ecc7fc821310d2083c31d8657035a472204dc42b00da4d6c02e40978126038423b8049023e026c96890f302a608fc1288097029205a204bc06d024238f402e81ef0856390402484771c76172c0b2857709fe028c41e8843107e390c23f84b30fb642743c7904f0e5a105413380970b9e0eac38a85f70d6e2dc208fc47700da024c02e8255029e047c0b4c47705ce143c230806d024238f402e81ef085609547138a430dc2390c38985951c4e012423b8ca7055a1fac131823f207246ec0b481b52659053e036805d024238f40f7842b1c8211b402484771c76172c2bb883d108620fc07588570f8a1f6c84e904f012e08c40a7806d00ba09546218e051c860f3c21581ef00be38f42bb81f91fc2000c0c193d704ad060e1e780f300da017411f809504ce0ba40e684ff04f61354088414f80da017412a90c9047e4f5c0fc8b56824301b402e81ef0856390423684770a9e554c85285cf047e172c421883f213a224c3c7904f04ce192c32385f50bee017c1c386010d0a1d3c17886a91aa22312070c0e100da426c350805c823f31f401786570e364d5207dc0fb00f903a623686a081c311d4a44806d00ba09540249553214a52d40ef91b5047e4b640708f5d1ff2086c78a88cd082209aa070d2bb18ca20f410d87a500fa038488280fa81c304dc78740b387624ffa04bc57700da389c02e82551486079c07090cb2ac20cfc1234073847e3fda036c06d2b72025a036c06d00e652340f1407380e6337c0748072814706fc95b407380da523403980b30e3e35346fb846b01465332059c06d291a363c04b8dc5043652340368d8f00e60c8434c8df680e71094036948d023d00be1188c090719009e017802680db01b40598073030600e40c381210e0a337c7904121884e11b495d82b3163a20f42d584991032053c0904183830601cc01c842719be39f405281a51ef23c849238ea4834b11b415985ab08ca10fa0c1c073016600e42138e4d2aae391a090c14b08c2182411981b126de0484ad240738306337c0d2818300e602cc337871f084e34220d2c32100e5060e0d2807300da09542138321030616aca4b846b0b8610ba0d2c0b3291a38cc382806c83071824119920481c303840364073816601cca46818319be397a0c1c07319be01b403980b304aa109c24f94bd163a19bc2ba816b034901ce0c1806d00e606dc10a8f32836f01cc07480b3084e38cc9238e11093e2c743d0866e80e703a4039806d030602cc10a8e2c830701b421381e70df1048e397940e81d311dc05280e881c3079c3ea8ebb00bd02ce059806d0072109c07081230436060c790838d064216ac43994968307084c12a846d056616ac3049204824702cc09188731c29048e19080e1816601b401c842701c2481c7bc40cb83a6367a059c06d042e02cc036860f012653a410e842726461264024847704aa0fa470a80cb0416060a065d1bf059502ce06580b300da58047cf82170d31032e213806d257620f43d2807d107e413c2368b1d019644a2059c0b300da09540b5858d034903862139146816701b421380b301c2048c34c821b240e3cca091c427240e3e7a070c04908ee109c95d8c65107a210c41f821b0f4a4274827842f00fa03ac09382390b2e03840af91f5047e07bc89481c104cd03862138643257502ce024847700da42940b5823f0f4213040db8507082a144c2e6915f04263fe204bc097014e048c059809700da01740ec81c70b2605341e583e9046e118438f8d4d069e449c65d94f10a92038424c82a9297216ac96f8435112e0fbc136881d1b2236943da80e5284507660ec8039047604dc6ec41c7807236147dd8ddc824745b404b411f9b1e481c6f840b3812e02cc5bd80b3012e452c04b806d00ba0fa408f81c704e5047e04b806d00ba047c2128fbb044654846c7411f824602cc04b806d00ba109408f41c7815a071a08fc2791b1a1184140811f1b210a066c5846b0af6495c23e427984f22142091c123012d09e6ad3812b1af902ce04b80a7016509ce62c8d8084534a1424d935d052a0c040d041c7845a489c74681cb003a04ce3798325050a3f52059c06d00ba04cc2128229038e36246c080b31b1508a601c81c70f4236120e3d45504e504ce036805d084a08a409981c704e722cc1489110847700e46c282911bbd08a66be8da301ca0a420e3cd89248e3602099cb8d026204cc6c0409780da025c6da409d8ca60022036c06d00ba027405e4121a122005c8aa88a7252d027604e822900da01741f481208183164c2a3409d80ba01b411481c70182027415985ab084e2c7424c87130e061cd204ec06d0452071c060805d07d2025c7118593013a04861058162813b11843898121013908a619080c0836f11e402484c105fa40e20b3c0a519be059a060c0c100da06dc02e40c1818201b402e8427038e))))) (q (q (q (ReplayFast.packedGroup 6 0x373c2608475000a01249898f07082a105c04d8dd2805300c403680031b9a00a403680310006373c235800500ba00cc0528cd31b0500ce002806d0062000c6e985fd1b9e13fc23b804900ba0954307888f0e5e0272014c049006201b40018dcd000a01740038d83043e00a46dc8dd30092001c03690a5047e00c40018d8308da150402f4031806211b402c4031806a01b402e80310072000c12a80050c1e016403a804500de00cc6ed406f824e04dc9d08dd8808b01b402e80310072001410f8003063a22ac20b85ab008a376c2bb93c31bb10116002803100da017410f88ab0bfa020c3d590890c3a1a2c449909d0f460c7420b80030072321c64193bd1bb24ad403786eb1b760f7c1ee8663100244146cc91410712011203ac0350aea0014307842d04fa01d409380931abe38bc2d0922e812751bc036805d000a00d400182550c1e37cc045c745013901d6216827d0b9e51bc23b8049000a01642fe80350aea01b402e8031043e000c12a860f010622ac02f87ab0b5608fc84488931abe40f430e86451be61b9c39686530f01017e036805d000a087c18e8083082e1eac13e88930b890166001806d00ba00e46ef803504aa0014307946f006637da01ac003006a11b423594db28de37da022c06d00ba001410f82630bc62c5201ac06d00ba001466980318062000c01c8d85000600e401a95b51bb100d601c8003006a15dc2be8ddb1bc23224642800702d6029423c8045008e438404f40358072000ca6d805901e236ea019c57b013900c6a37808b0006362c036805d04aa0014307865300ea363a001c00500da017401c8093012e000c71b92df043e07bcad68ff923ee11ac11f80311e0e3d1a001c00500da0174061908b0f4e413c3d18fcb0f56422410f809708ee07bc21590d92b5a064c7fc83af00be0ba421c843b08d611ec11f8383000600cc01a861b0eae40e485286ff0b62054c6968d311d2a345c08987f726220cfc45e944e8187024c04b806d0856017412a80050c1e194c72080c300ea38f2061c477000a4294aa9809b847e173cab54097813601b402e8039000a07bc2158097043e56b47fc91f70872119c235823f006202840a9816b23ea0a6204bc0930072026c726806d00ba10ac00280972575026e215806d00ba07bc00282550c1e51bc216938f04fa1314329867500122e143a28d031f6e1d0417d8303101d025e41f904f107a1f6c0f78219062d024e036805d000a183c12a8653014a026a045c147000901d6012800880b30014036805d090620f442b907903f5009623680eb00e90016012800504fe00e402c8005004a01b42298dc880b300140128d8500da372422e8c891bbe024c02e91f3042e1eac3d38c650fc2434420b860903d242b411f86ab1b76101c64d8282800b01b401c8025000a3d2404595b500b1022e002806d00ba00e40128e4b042e01fc3d2883d0b963e0a02cc025000a016401c8f8280b301b402e8039004a00147a4842b007201647bb92bb107a1ec43ed808b01e200fa045c1e7005a117c275405980723ddc0458e4a800b025c00280252b6a01b402e81ef04aa07e402c409780da017401c8025012e393421586a114b630943518872812f10ac036805d004a0014061846d08c200e4049825501c217042df809718fa195c9ad8caf225e1a5204bc0c3004a001407085bf0b820c84036805d03de118428e80390126025c6578e291c9244bc10a86e11c9e09dc38995c681c30c84036805d0c1209540f784610a3a00e4902838d0426025c7148e490dc20ab472782770fd61c4c131823f095638bc73785430026113c8dd40c380da01742368039004a1a8471b409788da095436b4005800a00f6229803c80b30294223403d8466182423280a519be39f48d14007814a4a22002c06d00ba00e4012803d000a3dfc7bc86831c990016012803d10e601b402e803903de025c02c8e490b9606140f0883d107600140008007006a00cc3e287db058200e46568ca9038a38a46218e07214244dc0ab830d01ee1fea02cc8730d4100f6036805d04aa07e40f7803d0072016204bc0390d42391a02cc47922f2144428a845d01220094049806d00ba09540b5858d2a7606f492a87b90c1613dc0a88681160a195c35e88c6807b01b402e8039004a38dc01c80e91e95009602c803d00da3744061802480b3059c012c03d012601646c6806d00ba47cc3d2883d04aa025c6fa846b090615ec3298024812f024c01e80591b1a01b435f805c80b3016423b94e922f21b3c02c847722f2182422e804929d201b402e825528de10b413e938f098a12fc0fc93fb04561bfc28b82d9047e0754443866904d6045426782b9060e0eac04b821300da017413287e9213a1e94421807f1b124f4c6c54097820a4a643b9877a80b301b402e8dd308da360c024847723e6085c3d587a524d6224c41e841700b23734173850f004d0166036846d27a6140c6e7403d812e00f41248058814711dc103405980da017412a81f9012e00f402c8328812f059c01ec06d00ba095401e80970ca6096204dc25505e9025e01e806d1c7e01740748f66807b024c04b803d0c1253a423b91e90d9e11dca74806d00ba095404d806d00ba095423b81f903de53a409e866f0856028c1098ce5090210b441f827d271e2e149fd904f0bae46d4262865728c2017c33481052166) (ReplayFast.packedGroup 6 0x1dc1ed82c121da02eca3285ff00be0a7c3318801028a01b48eb827b026e0a6414e818528ae1eac3f0845d0f4e434410b80e911261e3c3d1882300ee0f6c16090ed017651942ff803b001603cc426806f01f21ea47f3880709fe057c16f8597034614b49dc83ab0932113c1a2855507ed051608380c7062208c418c8a6a81f309ec0368217020e017c14f82ad055e031c3318231063220041888a6a807701b402f829f082e0acc2e885f70806442c2fa808d007500b622e80ad00da03e40168145018e08cc30481f90566085415682da81f3078405684ff05320a7413d8137119a057c3d587a30f4e1ea487687e1100e43447f380f90aea15e403782df009211dc2168159207209f425f84c503be075412e90b3093204548f485310a32094c3738d4e85bf04dc03b806d020e061402f829f01d20f6ca3280bb058217fc62180c70c2e0ab416f82b305dd0b7e29184a106920d2c1d682de81f309ec46687a721a21eac3f087a303c202b40af813700ee01b40c2845d09fe07e415982171fee08fc6219039018e03a43ca84eb28ca01bc00b86410b2e05f48db8b9e811703e405680f90c1e0014052827b01160cb207cc00503c201d407c827b09fe0cf406380ef0f4601dc1c3811306660e0219ec075000a03e413d813703c213fc19e8113070e1e8c460438780ee3f2c8f281530f0e0e061c080e8867b01d400280f904f601dc0f084ff066603a419e91570f460e067658184867b084c10f90b1049601b2199c15f0f0d03e619e9011024e183c0f080f91fa20b86053809c81f3183c42e9089014e0ccc0364005853a51bc94e806d01d2061403a80f904f600141708264800b11e403a818528de0a7494e80f904f645e428a829908ba04dc074800503f20acc2e881510f722c0a170c0770a9e087c95a9157018e0b843d140f980ea01b405291d704ca293407c437f814e01b21acc21f06b100a60148237015601d21bcc01d1d1900a6014807486ef054c7e5810e86eb00740be437395c62bac2a88ae086db115c30286070c4a48da16dc36d16a107de2c98562816317f416d40338a261b7417240318c9a0f542cb80330062054471880b10e2a509c0fb43718bfa458a047c08f03790db605b920b0c750d9e393864f15910d8e8e1881d1fce1ed440b8fcb093e491c069435f818e0544156911d03390d7669e80e086b3020c7e4931486af13fca3c435386a64dda1aac35d24250d4e3d390d1209e1eac3f081eb04420ab47f082ef0386105c64d4351a51e05f2034c31919fa01a21a7c5fd10290d1e09b8c02863708c4304845d28c20c6c35343438b72088444843418442031a19fc015030909c60a98270826702b411692271d1a072c00e815f02650cf652680c6867717445ad43379fb2071219ac1c72aa2064a199c2652aa20612086c12f02220434197815322fe037a0e0d1e30185034615680b921420d2c068815303810cc6522837115910cb60f0807500de13fc09b86ed17d90cae368826a86531bb404941f1843e07c2192c12b018d0c8e7f48cee863b16e453a43178dde1bd410540f981f2031a189c01500d90c3600a81e086170cac1724305ab8a0992180cd3d02090bf608c917885eb00540ec42f38c1208cc294915e81a704b406942ef8442101a0b0cd4702c104e61d88138810b153c04241ab83563c32176c51108e10bae22e83fe827304e419e40af826202bc96e40d58a320352171c5d1229d0b860f08ecb220a140408942dfa4420c4a16ccedf02250b4615a82b9a6ea031a15bd171104903661c680c68017036464d800a808709947dd81d88017002c07f4035806a15aa001c00300850ad6001843c8567000c1f042b180065322155c0031b8d0a9e00182a68553000c5d242a18006540214fc00319150a760018c8c8537000c7cb429980063242063c003018d0a560018cb28523000c658428f8006395a146c00319690a260018e54850f000c6a1428580063502141c0031ac90a060018d6084ff000c69f427b8006361a13cc0031c1109de0018e5884e7000c6b1426d8006356a135c0030b0109960018de684b3000c7b7425780063e42124c0031f31091e0018ef08477000c76a423980063bca11bc0031dd908ae0018cf08453000c728422380063e2a10ec0031aa9082e0018f8e840f000c7c441fb8006394a0f1c0031f2907860018de483b3000c6e541d38006348a0e6c0031a4d071e0018f52838b000c7a141bf80063d3a0dec0031ea106de0018f568363000c69241a5800634a20c9c0031ea9061e0018f92830b000c6f4418380063e320b4c0031f3505960018eee829f000c748414980063ab20a3c0031d5d04f60018ccc8243000c755411f80063aa208dc0031d61044e0018d9a820b000c74e40f7800639d2078c0031ee103ae0018f6c81d3000c6eb40e180063912061c0031ed5026e0018ee0812f000c6a2409380063dca03ac0031bc501be0018dea80db000c6d6405f8006323a02ec0031c7101660018e1a808b000c65b403983d216e45d34035a0da15a2019c64d250900c61ea82288053095400a4003800600960558014800b11e40de400380da000c018811b00da00c400180291b9e374c002805d04aa183c012809c805300a4284847500da00c40018dd3000a01749d78d83214a087c11f816b1fe61eea014c06d0062000c6e680290aee)) (q (ReplayFast.packedGroup 6 0x3e432b415584ae3eec05e414588ee03ac097841d030e119c73e803d024206bc12b41338af211dc0758187026607ec0528e7d1ffe114c09082b10426095c03c87ac826715e423b80eb030e043403b8133028a095c7658881044a54e20a2c47701d6061c0a2812e826715e4097847701d6061c08682b10a3e04cc12b8145911603e40b2413384da4ad40f8842f02c20592086c57908f2054c0c3815f08ee048415880eb021a07ec0978603105a4ac2097c30d01560782086c47701d60f6c03c818708ce00f412b81552141030624c80c081ff0ab457b4097812e08ac4458272812311e404840fd874a027a07dcad70bca2b4a076c67d2765034e1c9919e817753a404b408f811e095a039c05f00b9019e0f38b5c80bf017c0de8067047601cc3d5908b063e071c0638c43064203ea039c067047602ec039805f037a42741c580c7220a053c069821f038e0c8407640d380ce08ec039909d04c6019c069823a81db03f428081be817703b405d80c681db06dc9aa81bf00be06f403388cd0f463f2c3d5909d026e064c039823b220a053c280912101fa071c10f84e706b102ee033823b043601cc0128ff903b102be0a68bb480e7017c0de8067047e429411d821700fe1e9c82780fe801b3f2c2828c95001a043202fc067047601cc0e3908b0f5642243d1821f00ee07340e9805f029e141407280bb037e03b40c984730bfa4c5491991390fe202bc34586eb02ae0f7c1ee910881db08ec0e3908b0f56422419a40bb80ce08ec0e3908b0f463f2c3d5908900ee02ec06380b903264c54765810d038902ee033823b0b26461437385b50175017e033823b004a0764076807b02be04d40638069047e079c02f40ed80ce08ec03981c721161ea47f387ab211203b40a185930a8e1b9c98a819281db071c2a781bf1fa20272039c067047600940ec80ed029e310c063813503de019c11d814f1886031c10d80830f4e413c07f814f1886031c10d815f00e640e207fc067047600940ec911b038903b63048067047600940ec850501da01f43d587e101fa031c10d80ff0612079c03995a3042103fe03380ed186601f207ec06701da00940ec807b00fa1e8c7e5823b046254240f38e7f047e017a076c131025e06fc06393550cae31f2033c067029e064c05680fd038e17f407f80c7044e04bc43e87a301da3f2c64a892f001a236c0e28271243903fe0c980fd038e17f40568067029e06c494e81bd08e6141407f81bf029a039403b807d11a6477207fc50508e617f403b813125ba1e8c7658337227103f60568067029e06c4099929d037a03f428281bf02624b7491381cb0f460c241bb40fd8b2632ea033c19300ce07f40e340f9815a072a033c5fd015a019c076d5410379019e0d29083038a01dc0b080c716f604d40338aef037d035e0a9835681a700940f781d881a33b2c0e240bb843e5104310408ba15a091cae2823880eb174460e405f9ff6017201dc0370faa1e743d291f3005b16bc147400580ea00140ec802d017a099405381b904f500b601681e1000a076403a803b00be044c73e84b504f5017e01681e108f2041c02f8465014a337c04882f280bf00140ec807504f602e4280812d093e23341a387a30f4e1ea47e590d11fce0574890403ba6264ebc20b920704f500b603a800503b200b413d8137093e00ec20b88b2807701d400281d9005a09ec01d916d00da11dc27f854f05320a749c7827d097e131431e806f042e017c81c86ff02a6425c089405f8b2e094c128888725261b04ae7840a8077076401d806d00be031c621811325be0d8a02fc1d904364b7c68e403b83b202b40998c4307964b7c16c402d800a07640c2816701d2029c025806c800b01d400281e101160994016811301f201b401d804908ee10b402f820104f5017e216827d017204b446682170f461e9c3d490991f9643447f381532072075424c80d7055a034a01dc0f900da00b40898079030a00140f0805f053e01d407483db01a209ec01d88cd00de1e8c3d490ed28ca0b047f380bb0bfe085c0a240d1814a03b201dc0e907b603e4036802d022602e403a812d00f2022c1328185000a078427f8299053a09ec46685970f561e8c3d390ed0fc2224c403878f1f96208ca3282c121a202ec8f291210bfe085c0a98309007603f407f80c702a20ab4068819f0ace1b9c29183c704062c5a07fc29901d20614118831b03f20acc819833a81fb03cc07e810301fe221c18d80c681db03e4036802d022602e403a812d011609940c2800503c213fc14c805f053e0a7407680e907b6475c13d8609042e515c84c933b0f961e9c3d490ed02a61b4c2ff90d11fce02ec0a2806f0b2e0d7c11882d7079e33949db4145a132055c27f933b025a15e435290ff0b5a4094346922081db00b4089800503c2022c132818508e6117414c829d00ea012423b92d10f0e10b40ac815301da09f425984bf110e07540ef860922f212741858103095e04542648d05091a15e40c5806e81f300140f0802d022601d40458265237202b4096818508e613fc14e9227045a072c1848153224200c43e2806f10c60d5a016c08b04ca001403a802d03e6022c1328075000a00b40f0833300da475c13d813709fe515c3d587a30f4e1ea487687e1100e43447f380f909420b7c29640f9830a475c13d80e900da085c09b94570f46) (q (ReplayFast.packedGroup 6 0x5ac2c6856d098605bca9d805b033a2ed4052813f0215019e026806702d616342b684c32a76016c0a44067824e09bc2c6816f02d6040c0ce8bb5014a0f24085404782d61634a9d954500b63cac23c8d03008e040c17d8bb4809b09bc0b5858d1e4e144c0b795451e5600b42a781f9168e2e645828bb300c62ec45528b6d00ce09ac195886f16e622a4545804d058a40bc5d740678e9a1d445d78b7d0d222a3a031c7490cc24ca4135405b805a3cac0b582a305860b34167867b046a018467d873d04aa04f414e82830b1a07d40f38b4717322dcc5d981090ea21d245828b7d17620da41eb402d80c6016c109802d05860b3c795806104aa07d467d82350546163c0b58281027a0a740f38067168e2e445cc8b73021202449d78d37021902466ae806104aa0a5411e83592662148c10e4067853a4bd4ae98ff90529018e24c805b042600b416182cf1e56018412a81f519f60a740f38063064256f497a95d3043a042c0638295054e4ddc3d587a9213a3f9c12f8ab10a61018e01680611e560a740f38255054a0a8c05e81b100c6112c22f82110d120a52031c02d00c23cac14e8255017a06c4031836f28de0432031c05b005a19fc2c7816b210e081478380130996018a02dc02d00c2016c97982191ab9016e0168f2b05860b3c030825503ea08d4033829c808f032c16e402d816a00b426684c10996133caa2816b0b1e1d14795854f056607e402d8091047e3c1c02385db019a09ac5cd85e5172d033643587d101fa033406e80fa81fb2d142f28b48819b0e3c0ad40919e5600b405a84c10a9e05ac3a2858f099e132c2669545056607e402d92df09560014257953b08f24ee405282ed01fa059c0488a5704ba1a041fc8013002e3c1c81985a880b72e1c5a18ad117060bc406e826b10de21ac45487d1009a0e7c0ad8b6517120e148288b76805b551405a84c10b1e1d14795816b0a9e033401682b303f210d496f8b8716862e0c5c0826b10de21ac45487d126da0aec15e815a805b0334aa280b5098205ac2c7953b1e5611e4159802d0892117422d845f02da001402d84ef09f5016e259803b882e016c0ae402daa8a3cac15980cd016a130417684b302d6163ca9d847902aa114c93d8a571cde00141fa8013082e3c1c11f803b02ae00b4070403b847200ec078415782ae296c04d415783da3f5a0aac2b30966055420b84d9277202940ae805b067e0c1413d405b806e00b402d879d0f361e94411915127260a6a0aac65303f20fd49f98ab6819b551405a84c309820bb40b5858f2a763cac23c84d70d82136c15981f92772029406692df029205b422485130a120fd41fb9241000a004c66b8166829311e489540fd8566117422d8167000903365688b81019a0be45b240b582d6163ca9d8479210e15ac2b695450892144c39c81492772029407e8049207251bc20a8ffd02aa01cc27a80bd016a46b4319415582d6163c07e90392536012423c841525b251bc07640fd829205ac2c7856d0e7211e42b58513210e54ec79581551e0e367c00e804701fa1b0427c85db086a0fcc2d491a482ab08fc0b5858f2a7611e40a493b9014a15b439c856b0a22144c224929b1e560014aa29087056640cc0aa86bd016a46b4340815709e612c40b38a570c65055e159800509c610d40ab924102cf0574045802c82bb03c407095c504b1055e36a83fc82ab40cc27a84f9086a0fcc122414982d6163c2b6873908f254ec2774145816208e4a35828e821b33ec140813d043a0a146de8d5c81fb4a4c84f40f9841604dc13b40f38cae542c59f40af81ca0aaa02bc07f0f561e9c84e904f03ce4ffc02b83ab076203cc05780c681eb0ca412c406f804a01ba032c4ab00ca0fd2068c73d02e603f200fc2890a3a009400292b1021a20940a9815f0f8a42840a4400b8a3a11dc01280050016007c14d808d9a7a096200fc445003e023405293030551023628e8477004a0014227808d055604c41808146811b05fc15a401f88f2023400f82b109fe39f40fd401f811a1474012800508ee002c23c80f9088a03d406888810f3605142fe801f105e038200fc0a5014e4c0c00f90e7018d051628e8025000a0a3c07880a5014e00dc98180bd0472007c3ea80c704ea064a07ac07901ea0a3c73e814681eb01e428e8477004a001407a8e7d060103d628e8025000a11dc69780e081a30b840708ecb051d023628e8025000a11dc03e87a7209e32f489a80f080a703440c9401582aa0012005c145001600f402c8477007a038428e8145002a001401b803d051e11e40fd828d052203e40f3842325621744561882b105a224c3c7808d0bea17dc2db82f10d76229407a87ef048206a40e7400b8a3a051400a800508ee03e42228157017603c404d827f050e05740e2821723e63fe486c87ab0f4e08fc12187e121a204dc0b084170636031c1a98053001505868f987a721a21eac3f082170f1a30941748051272a0ab421b415d802a11dc1f484b482af05140ab82390a3a005469e800482af14740a2801523d600120aac41d240d051623b847901f21474055803d000a489c1848145015a14ec0e5864d02a6078c049827702be37049588131247245f20a2c0f902d2193429d4133885a16fc0cd924081f311e407c410da56220943d28ac305a203cc75b40f9821a15e43a28133037a05140fd815500d6) (ReplayFast.packedGroup 6 0x276007809c817b003c18940bb801e0bd2004c00f001102d600782b2815b003c16340ab801e058a053c00f0179026e00792048133003c1234091801e195a046c00f047502260078238810f003c11b4077801e08aa036c00f0ca5019e007816480c7003c07b405b801e0f5a02cc00f0479015e007809a80ab003c0fa4047801e07e2021c00f00b100ee5178a9700aa2972019c00f0ca100c617192b0804f2c2c57f8b0900c62bb200ac77f060e421405b400fa2da02ac002803101e200dc1ed8015028e001c0c38505001e009c072803a8063003c0138015015600140198105006e463c958814f104a1e9402180310bde0ae2018c0150066003c08280ab000a4ac44148865104a1e94003812110e602b412a8061004e01ec08f9157042600c40e580d70235010e00a80e5004d00ce013801501ca003c0038873008e001c0758505017602b412a8061004e3a3429d80330396010c0d6864d088a054c3e487c501261ea4431835710fa030c0fb80c6808f02ac69e80048087489c0e583092aa900ee05c856e801f00ec00388730156001404680ab000a07ac0138077002a34bc2fe82250b6a03ac082861b001e1414929403b800e009c0c380f105360f6c112803a807f0ac41038505023d00ee013801500e21e9c3d180ab000a00dc03b814701722fd4497878b061217ec0d39222804f029c8b680e1004e0a2405580051a5e0a3a016d2d1085a134401681d4804f005401e8279000e07ec28280ad00f20a3c055800522da03841ed80372562072c7469227104a054c0d383090f8a2b0c00880c5021d0056013815f210602b400380a7002a02ac0028277051e07ec39781cb0121009e0af80ad039602ac0af80ad049a001c05381dd018e00543278b7b056a092c04c809f0526006c2278213024a020c18487ab0f52201c7f38027062e0ab41a4402d89ba57ca013c2490446565c12b401f8ba6007c3ab8753183d007e610875918d5005600a8591015a057c0a1905c802b007c12a8061015a057c1ea8597049a4d740d180152525007e003801f079a02b40af81c8803f031c05382b5003e029c32680ab000a02b40af908307aa165c0d18027030608a4061932101dd009e01384ff030e4ad40fd4027815a057c126908304aa01840558005004e011404892930e5a093c1044027815a093412a8061256a2e4c139800b29da4a4a00fc64d014e088c14d80ad2106165c00f8258802b02ac12783c5052d003637886ed007d00160c280050076009c05e81d908b6005413d806d04ca087c00381e1005a17f4021929702261f2c094807107b61e8c07490ab0dce461400680c68087164c002402d8076009c00280bd005900ee0138265000a092c0568cbf25a2044c0748185000e078423783db0a0a005413d8077007601bc05685fd1d9620e444087cd294a031c0a683cb0086054c2c981a08087141400a91e504f500ee0038027002a09ec0f081850bfa010c056923d0226092c96880e907b612ac9aa852b0f9500b625581d8804f009c00280c70bde009c06381d90b72005413d83d9000e04bc002871f029a061423080c107e2205c4108fcb21da310c08980e500e2141464a9121042617ec184837b0c75009e0168005007607640138b7b05660d0a013c03b03b200b41108015026a56ac20b92df08ee0124013403b800e0014230802d04420c9c01d80470b2a1c4c326948703f20acc156860905b618ac0258d5f030a03a42e88b6b206617542ed82d30369012e22a8202808f00ec003812f030a00b4110865700de1cbc304916d045a06ac07488590bb617445e9403b800e04bc002803b00de164c042403b800a0c9c15686090a76471c0fc82b324162db2019c3791fa900b613d801586fe001401e82552b6a02f40ec400780b600b40b58479008e0e842c68015014a001c0b894ad01a2006c009801d019e00cc36e820f0206021c0ce4015802a019c070803b051e0174aa2804b00b1005602b851d2a8a019c044809b007608ec79580148113085c01d805700fe1eac84e802d2a8a022479580570a3a0014016804707423fbc11f83751e0d019e023802d02d6019a044c0bd038e06dc0c9823b00ba087caf5403b80ae1474aa28f2b000a011c396802d08f20224a37803b0a261b748f48091016a03c404d80f504b2032e2fe90a6816b0514123888b0535024614780e101620a2201dc0570a3a51bc02380892a8a0bb42c68f2b000a00b41d086b100b605ac23c873d218a0e94009801d0422112c84382b300760fe426583fc807712cc22585a3022e295c01d83f680af011c358802d08f2015c048850925aa1b7439e90c50026116c284847925aa016c01682ed09563c8c1aa83fd020244ca048c0571e5600140c1954528de08dc44580c2811300b423c80a508be00cc068405780ae02240df82292a8a00f405e408982d611e4875805d2a8a022202bc047005a05ac02b80678092431439e851302e9015e02b80672a8a08da033c0911e5614242c490950966551411c809b047602f406d80668123016c94e831280af3cac12a8057000a0764044c3210179015e02b81c1037d015e10b8255005a162419080bd036e071401b805680cf118415b94d2808f00b4aa28657008d01369908070808f551479582b302d616342b684c309820134093804700ce0b4c04884d909b60222048c12704de)))) (q (q (ReplayFast.packedGroup 6 0x41440d98b408063105c011802b0e8a00cc0018011000e0014216806500e201bc12b80eb016217445e2803080e3008c00280f105362aecada828e80df00ac008814d018e0ec4011874500661cbc3c44065804600ac3a2803300dd015e011802b0e8a00cc0538007037a064c03992970e5e01c40a5814f018e04ac5a0401980ca1d743ab875118dd000e015874500461acc00186790cfa142c25380570a8a053433540038b9e0044003802b0046000c00c80a700de06f404b81930bfa1cbc2398b410c8a22343d2908b00ba39f40388325029d01be008802b000a38bc02381ef00a32ecc5cc875101c500660158745004600ca001c019002200ac3a280230066053406383b100060144032c75d18461d2461040518286031c011802b0e8a00cc0c680ad02f21e1c2ee86690cee0d8496987de800700ac008814d018e0ec40118745006614dc17284770296000c02880ad0bb501460118059178100660a686b308ae1694306805708a200ac3a2802300321c8c0288691006613d40c4872480af008c2a184ab20b6029c0d840518c1a1144003802b0e8a008c00c87230d2200cc392818d072e016c0c482c9081500d653e874d0ea21d2453c8a6d05ee29ea004c033001100be003809c8057001c011809c800b008c05380bb08b600ac255800507ed008e01a80230b220242011c023001e0092011c02300ae00f405a8011004a0224287802f018e039410d80830f4e43440288073029e12648964057806a12ac1658090805f008c38f8547093238bc0448057005e01ba02bc50f007a02d407280d28047022429b8535299a00f405a80c70112009429a802300e60146008821b00ad008e0448537024e004401e80b5004a142c2868035046a019462d924103de105c109802301061eac3d387e121a2014415680d8811300942308011007a02d4044821b018e1c7c0a68548811300d411a808908c200f405a82e5017212ac24c8477016e2224093806f0852419a05cc0350e6a024205bc091006902d601280b507d200dc055803508c2024438980070b2a182402385b9005e031c025806d055a2da41a682da805f00bc06b9184816b02ac02e803501221c4c2ca8477009207448dd8e2e81570d74147403598fa00d2042c5cd014500d601a84610022031c402920b03d20ab45b68047004901be0c980bb1a7a071201ac713002200f4063803500de09dc0b4933d026a020c3d5909d006e34f40498263009211dc11f800723ea02840f192db0235015e09a80830f4e434482787ab0fc20ab40f3805103860bbc1f587d4806b00442c98085006a015c06383b10e321c4c0558b7520ae00dc5be4035807a1c4c2308295008a07ec1b78509006a12f41aa40ab8b261c4c38380ab0e4a001c39d40ab8022031c10d8593010a0e6c5c580070c6201ac0c38d5f1a7a03aa054c0470639028e3049461042208c4051409b872e0f4c43d405583ae0c0c027c04f00a9011e0278046800b10cc0024025804a0012015c02b000902660548004811b0584008402794a2009a045c0a70189019622e80648113112c1b6404b816e012a007d4e9001d00d623c8034810f436400840819ff2004203bc3e7002101c6052930280db0854008406982be01a2001c0030021019e23b811480c711dc9fd40618102004202bc007025d01360af80d480870944ac9403783de0042010d367286a027a008c0250042021c00880a7000a00f490180428043008400880a7007a010c072807d000a465c00840218022029c28791e70022029c01e8043000e057c63095790286019c8db80210b26449c1508622802302340088063006e48f40434037806e026400880631886023400880631cfa010c09b80bd00ae020c3d390d10f46208c3d587e1018e01340558597000e019c27f803701321174044802500ee018430482ad00da002c175807109320fd421680dc80e302d4177406d9fd61b9c02580b5008e2d9a02bc01100c639f41a08042809b00440318e7d0086001c033804d109a031a026c01100c600dc6218098806f00440318e7d0086183c044800700ce02f404e834f00ae11dc37f823f01150046044800700ce02f403c8505009a021c0968011013201b404e882f0af21cbc7e8805701ce21549ec89310fb100460268087017201e404480bd00e2084c04d805707b600dc95888250f8a004430482be813701c4109808d08ba0134083800700ee018423b842d02b209f425f825d0616302431d4071811a0134043803d0086041c044800700ce02f48ab90990f46054c41192b100ae11dc2169039037609f2026c08d00ee018422d80710132013423b809b0b7e170418a86790265026e0268d5f01190136046809b2b6a010c0838089017a013402b409b811a01c404c807700c2084c074805708ee18241738f3b013503a6109808d00e20264ada80430252001c0338505017201e404480bd07b600dc95888250f8a004408881a7032d01c604695b50086089404485fd0c1e041c00380670f96426403883db02a61eac02b8893207208fc1b8809c81bb4ac402b40db827604c40638c430209035e02484772805034612892d0819f222c0c140c5811a06f4062805c819b00940028007012201ac055888b02d10316053809700be06fc0db908b09320c8a04bc0a7038d00c60f78030801f003c04b40c1801e03ca045c00f0115) (q (ReplayFast.packedGroup 6 0x5e002802e801300140038277007a0022006c00300220eac012800d002606fc2149218802700940078597000e000c0078137119a1e9c3d4904f10363f9c89a870b038a06f402f804909fe126422680ed00ce035c29885d70dce0b4c6a7400f800600141059203036d00360028025000e027422e800d02d234f4049803b085a0084040400d800a000c0128011001e001c04e83ab0b2e003406780150185003600280130b2e00940078007013a01ec1d5803b00fe1eac3d4909d1fce00540068417000a0094008807f0f4e413c003809d03de3f5c06d827f050e02041c1808c801b001404e801103de46cc001845d06360ad4006849907ea352400b946102fa18c431591b70f01003600683990a610056304845d085a0564031827d098a011c051867503aa4b644438253099a133c33b87430029004e0088217004a165c003807b026e004c063832f0672007e0028003013a00440f7804700962d8457b8b6702a2002c17e4013800a009400886e70b2e001c04e83ab03de011c00f823f00261dfc17c823116ae51841be800b003b00748dd401f81020092009c005000e46dc04e823f046239fa006c00b0a6500160068099003e004c008800d0e8a02440f78005033206540c7883515aa2c1444b80c916d9008611f808504f900160288004803f00143a2800720a5004e009800c800b003404c80470009004e0238098800b1d14048801f0006003404c8011014a001c0028745056a02bc026873b1e6e06640f78012803f00343a28091000a007c0c781990181007e002800d003e0634247401b856a006662180ae800b0034002818100060034002809500221d14052817702be02bc0488728800b1d1400387cf000e00343a28025000a006c0c780910031006e00680a50036004401080c728420ec45894021801a029400d80110e8a0084394803304620102010c745112e55d200dc003024e0ad4057806905f255d2002c01b089e0014008800d031a06640f38026800b000c0068005014a0ad2002c00d00060294002401b80060bfc357800d0e8a006c02d80a5031a00840578d47063244ac05f811c80430bfc3a2805b001a06340cc80210c1208c4048806b08ba18e2010c74500662cbc59f87491681006e00186af001a1d1416a82cd05a6094c1ca80a100360074108817d08ae00cc0c68125014a04fc05780c728424c7a009c7690e3900363a2800d0026001c0278021006a00340278013007e00ac0038745004229f409b8a35002229cc0c88a6d07621d2c0638feb02820ac201fc013007a008c009803d0056001c0fd8579007e013c006874500ae1e1c0708011007a001c012803f03ce014a02bc00726ce2c3c0bd8bca80a700940038745019a024422e8a71008e2eca010c02120a60244a4c404f8026001c006874510b2013c0488aca809f00f40088217007f07ec397828e8077085c008402b8006004c01e8229030600340088745000e081c397821710b229f2009c0030056088c00880130452087c0068745006629da015c02b000e095c006874500660a6c3978acb206a50d477e820c8057004c01540318f0e0382015c0070dda0044011802b03f6032c0c3402b80563f42011c003024e008a015c5790dda004442e885f2112224c43090ed21160a3ca9c83710e5e076a009c003014e00347ff8097037e001c73e86ed037a00fc0a7857900f204b429788551f9642840a9878700a50036008800d002600ac01e9011045e031c003859f011d00ae015800d148a1d14048402b80060034011c2b5015e057c18c83b70055004e001800d0022004c01e8231018e0ad41d88a3b000e000c0c18745040e1cbcab18a4a8027000c0068745014e088c0df90110452004c063803303062914057884b040e0134397873b1595004e0018327026a0c5c3938a48801b000c0068025006208a4109812701061eac84e802304461d140198183061e004c0634023802208c405980c6801b00340188007024e004411880c70762008c11f80df0de200441d881fb051e15e439781390eb620244674023800600c4006823102a2057c0638007024e084c008809f089e002c1a883092506201c40187ab1196020c0fd8123051d004e00183650062001c3a280250116049c009400d800600c40038745004a022c0938033007600341b280138026008a01dc7450066049c19880030e8a0d9a018c00300221d1401e822f018e1c9c01983b1000e39f401f8031001a288c5108c21032205e462a87870af2018412b9567030d00c6001803d0e4e031c05381bf04460ab4242831717f900aea73815f1a35004e00986e70661004e395800700221d1427484df09da004c12d803b0e8a50d41b5833080270c0ca0a83fb07ea004c222804f04a24f5a011ca9906621d5c55a400582fe02ba001c02300561d1400380110006118c22d80a7006601cc02e8097037a064c29f821f061e17f40638599029e039449887ca8007164c003802b0e8a008c00186b11dfa07948db87410e76414ca1a844f059a19dc106854903ee052c02c4003802200ac3a28023000600cc018800500ae4e64032814d00ee016406383b11782063453b400584fa008c01580a7000e001425581bd012e064c1a781c48063008c01587450066029c0038031037a064c02b872f0996138c2728c5718960dcc3928c6d0aa61d4c5a78c6f02f2) (ReplayFast.packedGroup 4 0x5401e8019004e0a5402281fb00ba09dc14784ff0e16205c40e88231fce008401192b105160f1c1e980e10016034443d4027803e006409b88cd0f4e413c40d91350e1607143c3801302f2291200fc011004e085c0138213003e024411a8015007a006402281fb00ba0a3c27f870b19ca20747f3802100460a2c005809a804f002400a803d003e0064008802700ba0a3c01b870b103e205c84e882304c24ac411f92d101c1009e0048086803f00240148015007a009c01b80450122165c11a801900461824023802b018e012c156801f16c62d9c18483c707a6002c021887a8057002411883cf16a500a600480370122011c03680c7079e2972013c0090076021a00cc0090006004400a803d005208a410b93ff0fd21e949bb80830032031a00ac005013900360168014801300340044021800608a4214870b1dbe205c13c882302be4ac40184017807a02ac022801480130eac00b803d004a02ac0048597008a001c0138015000609f40248037007a08a402e8021093e10a403380551701009e00183ab002e00f401280ab0022001c11480090b2e105c216805d093e008435b80388043000c01e822903f613fc02e849f0e1620747f380270efe547c0104027800600f43738715056a14c2010c003007a0174114849f00221d0ca54844d0151))) (q (ReplayFast.packedGroup 3 0x7bc0238015007a003400d801915f2063c5bc800b22f2001401d808316a61eac118909d02a2097c08c823f003a05f2002c005002a00f400b82768037000c01e801a804300140018015007a008c01080f9079e0ad2010c00d002a06340104023800a00f4036803b018e0f3c13b4021802207bc0238af50462031c1ad80fe803f00241348010801b004400c800d002a00ec03f87ab213a007c01e80230012011c0f78a3302f2064412f8a61047e002c04f401f802200240238882801b00140048021003e005401e804504ee0a3c01b802716fa00340ff807501c1009e002803d006e09dc1e780c7008e0d6c5314021800a) (q (ReplayFast.packedGroup 1 0x127c38591a7103e205c000909d2456099c31f88b0800b005400d800300320044007801300fa0f3c3d580c7213a086c01b801e8007008400180090022) (ReplayFast.packedGroup 0 0x7004a002400a803d00320044001800503f60174147803707b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37657 : (runProg 6 (evenMask 217) (s37657,get4 s37657 0) p37657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37657 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1069 85),(R Z4657 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1773,(R Z5659 u56 56),Z1773,Z1773⟩,⟨(R u37 Z2714 37),Z6920,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1241,(R (R Z4822 u8 8) u56 56),Z1241,Z1241⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5990,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z7343,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4076,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1428 91),Z5082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z6490,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3186,(R Z7680 u119 119),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z811 80),Z4348,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u27 Z1554 27),Z5373,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6720,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3314,Z7790,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1112 18),(R Z4713 u56 56),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1825,(R Z5748 u56 56),Z1825,Z1825⟩,⟨(R (R Z2779 u38 38) u56 56),Z6979,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3841,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4864 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2136 10),Z6061,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2981 121),Z7365,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1489,(R Z5144 u56 56),Z1489,Z1489⟩,⟨Z2332,Z6536,Z2332,Z2332⟩,⟨Z3205,(R Z7703 u119 119),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z827 80),Z4444,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),Z6776,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3359,(R Z7840 u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3692,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z4761 u8 8),Z1155,Z1155⟩,⟨(R u37 Z1885 37),(R Z5785 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2821,(R Z6999 u119 119),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),(R Z4892 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2201 108),(R Z6096 u119 119),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3097 108),(R Z7397 u119 119),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 Z700 80),Z4204,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1518,(R Z5189 u56 56),Z1518,Z1518⟩,⟨Z2374,(R Z6570 u104 104),Z2374,Z2374⟩,⟨(R Z3262 u119 119),(R Z7732 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z4520,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u80 Z1635 80),(R Z5460 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2584,Z6834,Z2584,Z2584⟩,Z3439⟩⟩,⟨⟨⟨Z183,Z3750,Z183,Z183⟩,⟨(R Z1223 u56 56),(R Z4792 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1939 101),(R Z5857 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2928 57),Z7026,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4000 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1395 27),(R Z5032 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),Z6452,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3144 121),(R Z7652 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4276,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1538,Z5340,Z1538,Z1538⟩,⟨Z2407,(R (R Z6622 u104 104) u119 119),Z2407,Z2407⟩,⟨Z3293,Z7760,Z3293,Z3293⟩⟩,⟨⟨Z985,Z4584,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5568 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2650 52),Z6855,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3604,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4668,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1797,(R Z5694 u56 56),Z1797,Z1797⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6924 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3816,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1245,(R (R Z4834 u8 8) u56 56),Z1245,Z1245⟩,⟨Z2086,Z5996,Z2086,Z2086⟩,⟨(R u57 Z2950 57),Z7350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨(R u101 Z2304 101),(R Z6501 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,(R Z7687 u119 119),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z815 80),Z4364,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1564 27),Z5380,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u80 Z2465 80),Z6725,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3319,(R Z7803 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1123 85),Z4724,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u52 Z1834 52),Z5769,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2790,Z6983,Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z3860,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨Z1307,(R Z4869 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2145 108),Z6065,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4160,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1501,(R Z5161 u56 56),Z1501,Z1501⟩,⟨Z2348,(R Z6540 u104 104),Z2348,Z2348⟩,⟨Z3209,(R Z7709 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4460,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1603,(R Z5408 u56 56),Z1603,Z1603⟩,⟨Z2537,Z6819,Z2537,Z2537⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3706,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1176 85),(R Z4766 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1891 101),(R Z5819 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2830 u56 56),Z7004,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z471 10),Z3886,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1381 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2250 108),Z6254,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3110 57),Z7637,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4220,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1525,Z5205,Z1525,Z1525⟩,⟨Z2379,Z6590,Z2379,Z2379⟩,⟨Z3267,Z7738,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z945 27),Z4536,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1644 80),(R Z5490 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2591 u82 82) u116 116),Z6839,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3446⟩⟩,⟨⟨⟨Z187,Z3757,Z187,Z187⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4797 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),(R Z5864 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),(R Z7034 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4016 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z5052 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),Z6456,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3160,(R Z7658 u119 119),Z3160,Z3160⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z4292,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1542,Z5346,Z1542,Z1542⟩,⟨Z2429,Z6662,Z2429,Z2429⟩,⟨Z3298,Z7767,Z3298,Z3298⟩⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4600,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1712,(R Z5604 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2657 52),(R (R Z6861 u104 104) u119 119),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3616,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4684,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1814,Z5714,Z1814,Z1814⟩,⟨Z2758,(R Z6930 u119 119),Z2758,Z2758⟩⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1249,(R (R Z4845 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u121 Z2102 121),(R Z6000 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),(R Z7354 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,(R Z4108 u56 56),Z643,Z643⟩,⟨(R Z1472 u21 21),(R Z5111 u56 56),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2313 101),Z6514,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3197,Z7692,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z819 80),Z4380,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1571 27),(R Z5386 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),Z6730,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3327,(R Z7809 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨(R u85 Z1130 85),(R Z4741 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 Z1853 108),Z5773,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,Z6989,Z2797,Z2797⟩⟩,⟨⟨Z391,Z3866,Z391,Z391⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z4883 u8 8),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R Z2168 u74 74),(R Z6069 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7376 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,(R Z4175 u56 56),Z680,Z680⟩,⟨Z1507,Z5176,Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6551,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3231,Z7720,Z3231,Z3231⟩⟩,⟨⟨(R u18 Z892 18),Z4476,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1621,(R Z5413 u56 56),Z1621,Z1621⟩,⟨(R u52 Z2552 52),Z6824,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3413⟩⟩,⟨⟨⟨Z149,Z3719,Z149,Z149⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4777 u8 8),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1896 101),Z5846,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2907 u116 116) u119 119),(R Z7010 u104 104),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z3976 u8 8),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1385 91),Z4942,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2254 108),Z6270,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3118 57),Z7642,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4236,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1529,Z5314,Z1529,Z1529⟩,⟨Z2388,(R Z6595 u119 119),Z2388,Z2388⟩,⟨Z3274,(R Z7743 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z964 91),Z4552,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u80 Z1649 80),Z5501,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2600 52),Z6845,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3460⟩⟩,⟨⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z1232,(R Z4804 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z5953,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,(R Z4032 u8 8),Z560,Z560⟩,⟨(R u27 Z1404 27),Z5066,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),(R Z6464 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3174,(R Z7664 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u71 Z768 71),Z4304,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1546,Z5352,Z1546,Z1546⟩,⟨Z2433,Z6678,Z2433,Z2433⟩,⟨Z3304,(R (R Z7774 u104 104) u119 119),Z3304,Z3304⟩⟩,⟨⟨Z1021,Z4616,Z1021,Z1021⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5634 u56 56),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2667 52),(R Z6872 u119 119),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1108 18),Z4700,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1819,Z5737,Z1819,Z1819⟩,⟨(R (R Z2774 u38 38) u56 56),Z6973,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3835,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1253,(R (R Z4855 u8 8) u56 56),Z1253,Z1253⟩,⟨Z2117,(R Z6024 u119 119),Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R Z7360 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z654,Z4124,Z654,Z654⟩,⟨(R u85 Z1481 85),Z5122,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2322 101),(R Z6526 u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,(R Z7697 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z823 80),Z4424,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u91 Z1585 91),(R Z5399 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z6770,Z2488,Z2488⟩,⟨Z3341,(R Z7816 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R Z4756 u8 8),Z1137,Z1137⟩,⟨(R u37 Z1879 37),(R Z5779 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,(R Z6993 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3875,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z4888 u8 8),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R Z2193 u44 44),Z6080,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z3070 52),Z7387,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u10 Z690 10),Z4188,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,(R Z5183 u56 56),Z1513,Z1513⟩,⟨Z2367,(R Z6562 u119 119),Z2367,Z2367⟩,⟨Z3247,(R Z7725 u119 119),Z3247,Z3247⟩⟩,⟨⟨(R u18 Z901 18),(R Z4500 u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1629 u16 16),Z5417,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 (R u18 Z2557 18) 52),Z6829,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3745,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1203,(R Z4783 u8 8),Z1203,Z1203⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5851,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7015 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z3988 u8 8),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u91 Z1390 91),Z4950,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2258 108),(R Z6286 u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3137 121),Z7647,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4252,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1533,Z5321,Z1533,Z1533⟩,⟨Z2401,(R Z6610 u104 104),Z2401,Z2401⟩,⟨Z3283,Z7754,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z973 91),Z4568,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5505 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),Z6850,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3467⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3795,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1236,(R Z4810 u8 8),Z1236,Z1236⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5982,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2940 121),Z7338,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4048 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5077,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),Z6484,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,Z7675,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z806 80),Z4328,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1550,Z5366,Z1550,Z1550⟩,⟨Z2438,(R Z6702 u119 119),Z2438,Z2438⟩,⟨Z3309,(R Z7785 u119 119),Z3309,Z3309⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4640,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨(R (R u52 Z2673 52) u56 56),Z6877,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3599,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1070 85),(R Z4659 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1786,Z5671,Z1786,Z1786⟩,⟨(R Z2722 u21 21),Z6921,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3811,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1242,(R Z4828 u8 8),Z1242,Z1242⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5993,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7344,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4080,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),Z6491,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3187,Z7681,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z812 80),Z4352,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u27 Z1558 27),Z5375,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6721,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3315,(R Z7794 u119 119),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1113 18),(R Z4715 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u52 Z1828 52),(R Z5749 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2780,(R Z6980 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u71 Z380 71),Z3854,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4865 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u10 Z2137 10),Z6062,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2982 121),Z7367,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4148,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),Z5148,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2341,(R Z6537 u104 104),Z2341,Z2341⟩,⟨Z3206,Z7704,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z828 80),Z4448,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u91 Z1596 91),(R Z5404 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R Z6777 u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3372,(R Z7846 u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,(R Z4762 u8 8),Z1157,Z1157⟩,⟨(R (R u37 Z1888 37) u38 38),Z5787,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2824,Z7000,Z2824,Z2824⟩⟩,⟨⟨(R Z455 u74 74),Z3882,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1378 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2203 108),Z6246,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),Z7633,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z701 80),Z4208,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1519,Z5198,Z1519,Z1519⟩,⟨Z2376,(R Z6571 u104 104),Z2376,Z2376⟩,⟨(R Z3263 u119 119),(R Z7733 u104 104),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z4524,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u80 Z1640 80),Z5468,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2588 u116 116),Z6836,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3441⟩⟩,⟨⟨⟨Z184,Z3752,Z184,Z184⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4793 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),(R Z5858 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4004 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R Z5038 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2263 108),Z6453,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3150 121),Z7654,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4280,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1539,Z5341,Z1539,Z1539⟩,⟨Z2414,(R (R Z6624 u104 104) u119 119),Z2414,Z2414⟩,⟨Z3294,(R Z7761 u119 119),Z3294,Z3294⟩⟩,⟨⟨Z989,Z4588,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5583 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2651 52),(R Z6857 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4672,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1799,(R Z5703 u56 56),Z1799,Z1799⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6926,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3817,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1246,(R Z4836 u8 8),Z1246,Z1246⟩,⟨(R u121 Z2093 121),(R Z5997 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R Z7351 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z639,Z4096,Z639,Z639⟩,⟨Z1457,Z5087,Z1457,Z1457⟩,⟨(R u101 Z2307 101),(R Z6502 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,Z7688,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z816 80),Z4368,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u27 Z1565 27),Z5381,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),Z6726,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3321,(R Z7805 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1124 85),Z4728,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1837 52),(R Z5770 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2792,(R Z6984 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u71 Z385 71),Z3861,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u18 (R u10 Z1321 10) 18),(R Z4874 u8 8),(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u108 Z2154 108),Z6066,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7372 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4164,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1502,Z5165,Z1502,Z1502⟩,⟨(R Z2350 u38 38),Z6546,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3210,(R (R Z7710 u104 104) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4464,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4767 u8 8),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 Z1892 101),(R Z5834 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2831 u56 56),Z7006,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3888,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1382 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2251 108),Z6256,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3111 57),Z7638,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4224,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1526,Z5276,Z1526,Z1526⟩,⟨Z2380,Z6592,Z2380,Z2380⟩,⟨Z3268,(R Z7739 u119 119),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z951 27),(R Z4540 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u80 Z1646 80),Z5493,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2592 u82 82),(R Z6840 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3447⟩⟩,⟨⟨⟨Z188,Z3758,Z188,Z188⟩,⟨Z1228,(R Z4801 u8 8),Z1228,Z1228⟩,⟨(R u37 Z1960 37),(R Z5869 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7035,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4020 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R Z5053 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z6458,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3166,Z7659,Z3166,Z3166⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z4296,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1543,Z5347,Z1543,Z1543⟩,⟨Z2430,Z6664,Z2430,Z2430⟩,⟨Z3299,(R Z7770 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4604,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1726,Z5612,Z1726,Z1726⟩,⟨(R u52 Z2661 52),(R Z6862 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z4688,Z1095,Z1095⟩,⟨Z1815,Z5716,Z1815,Z1815⟩,⟨Z2760,Z6931,Z2760,Z2760⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1250,(R Z4846 u8 8),Z1250,Z1250⟩,⟨(R u121 Z2106 121),Z6018,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7356,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,Z4112,Z644,Z644⟩,⟨(R Z1473 u21 21),Z5116,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),Z6516,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,Z7694,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z820 80),Z4384,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u27 Z1572 27),Z5388,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6767,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3331,(R (R Z7810 u104 104) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1131 85),(R Z4752 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z1859 108),Z5774,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2800,(R Z6990 u119 119),Z2800,Z2800⟩⟩,⟨⟨(R u80 Z393 80),Z3868,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1355 u82 82),(R Z4884 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2170,(R Z6070 u104 104),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7383,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,(R Z4176 u56 56),Z681,Z681⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R Z2355 u38 38),Z6552,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3233,(R Z7721 u119 119),Z3233,Z3233⟩⟩,⟨⟨(R u18 Z894 18),Z4480,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1624,(R Z5414 u56 56),Z1624,Z1624⟩,⟨(R u52 Z2553 52),Z6826,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3415⟩⟩,⟨⟨⟨Z150,Z3722,Z150,Z150⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4778 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1898 101),(R Z5847 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2908 u104 104) u116 116) u119 119),(R Z7011 u104 104),(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R (R Z2908 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z3979 u8 8),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1387 91),Z4947,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2255 108),Z6272,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3123 57),Z7643,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z724,(R Z4240 u56 56),Z724,Z724⟩,⟨Z1530,Z5316,Z1530,Z1530⟩,⟨Z2389,(R Z6596 u119 119),Z2389,Z2389⟩,⟨Z3276,(R Z7745 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1651 80),Z5502,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2636,(R Z6846 u119 119),Z2636,Z2636⟩,Z3462⟩⟩,⟨⟨⟨Z192,Z3763,Z192,Z192⟩,⟨Z1233,(R Z4806 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1972 37),Z5954,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R (R Z4036 u8 8) u56 56),Z565,Z565⟩,⟨(R u91 Z1421 91),Z5072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),Z6470,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,(R (R Z7665 u104 104) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R u71 Z770 71),Z4308,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1547,(R Z5359 u56 56),Z1547,Z1547⟩,⟨Z2434,Z6680,Z2434,Z2434⟩,⟨Z3305,(R Z7775 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z1032,Z4620,Z1032,Z1032⟩,⟨Z1752,Z5638,Z1752,Z1752⟩,⟨(R (R u52 Z2668 52) u56 56),Z6873,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1109,Z4704,Z1109,Z1109⟩,⟨(R u52 Z1821 52),(R Z5739 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6974 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3837,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4861 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u10 Z2124 10),Z6054,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2978 121),Z7361,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z660,Z4128,Z660,Z660⟩,⟨(R u85 Z1482 85),(R Z5123 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2325,Z6530,Z2325,Z2325⟩,⟨Z3202,Z7699,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z824 80),Z4428,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u91 Z1586 91),Z5400,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),(R Z6771 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,(R (R Z7817 u104 104) u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R Z4757 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1880 37),Z5781,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,Z6995,Z2804,Z2804⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3876,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1363 27),(R Z4889 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2195 u44 44),Z6090,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3075 u44 44),Z7389,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z691,Z4192,Z691,Z691⟩,⟨Z1514,Z5184,Z1514,Z1514⟩,⟨Z2368,(R Z6564 u119 119),Z2368,Z2368⟩,⟨(R Z3258 u119 119),Z7726,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4504,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R Z1630 u16 16),Z5437,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u18 Z2560 18),Z6830,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3746,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1206,(R Z4786 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1936 101),Z5852,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2915 57),Z7022,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z512,(R Z3991 u8 8),Z512,Z512⟩,⟨(R u91 Z1391 91),(R Z4962 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2259 108),Z6449,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3138 121),Z7649,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4256,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1534,Z5322,Z1534,Z1534⟩,⟨Z2403,(R Z6612 u104 104),Z2403,Z2403⟩,⟨(R Z3288 u56 56),Z7756,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5535,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u116 116) u119 119),Z6851,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3489⟩⟩,⟨⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1237,(R Z4811 u8 8),Z1237,Z1237⟩,⟨Z2016,Z5984,Z2016,Z2016⟩,⟨(R u121 Z2941 121),Z7340,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4052,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1425 91),Z5078,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),(R Z6486 u119 119),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3181,(R Z7676 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u80 Z807 80),Z4332,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1551,Z5368,Z1551,Z1551⟩,⟨Z2443,(R Z6704 u119 119),Z2443,Z2443⟩,⟨Z3310,Z7786,Z3310,Z3310⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4648,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1762,Z5646,Z1762,Z1762⟩,⟨Z2700,(R Z6881 u119 119),Z2700,Z2700⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1072 85),(R Z4660 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1787,Z5679,Z1787,Z1787⟩,⟨(R u101 Z2732 101),Z6922,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z287,Z3813,Z287,Z287⟩,⟨Z1243,(R Z4831 u8 8),Z1243,Z1243⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5994,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),(R Z7345 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4084,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),(R Z5084 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z6492,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3188,(R Z7685 u119 119),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z813 80),(R Z4356 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1559 27),(R Z5378 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),Z6722,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3316,Z7795,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1114 18),(R Z4716 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u52 Z1830 52),(R Z5757 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2781,Z6981,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u71 Z381 71) 80),Z3858,(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4866 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2138 u44 44),Z6063,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2998,(R Z7368 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z670 u69 69),Z4152,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,(R Z5153 u56 56),Z1496,Z1496⟩,⟨Z2342,(R Z6538 u104 104),Z2342,Z2342⟩,⟨Z3207,(R Z7706 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z829 80),Z4452,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),Z6778,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3373,(R Z7848 u119 119),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1169 u7 7) u21 21),(R (R Z4764 u8 8) u56 56),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u101 Z1889 101),Z5788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2827 u56 56),(R Z7001 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z460 10),Z3883,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1379 91),(R Z4897 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2205 108),Z6250,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,Z7634,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨Z1521,Z5203,Z1521,Z1521⟩,⟨Z2377,(R Z6572 u104 104),Z2377,Z2377⟩,⟨Z3264,Z7735,Z3264,Z3264⟩⟩,⟨⟨Z936,Z4528,Z936,Z936⟩,⟨Z1641,Z5472,Z1641,Z1641⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6837 u119 119),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3443⟩⟩,⟨⟨⟨Z185,Z3754,Z185,Z185⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z5859 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2930 121),(R Z7029 u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4008 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R Z5043 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),Z6454,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3155,Z7655,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z4284,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1540,Z5342,Z1540,Z1540⟩,⟨Z2418,(R Z6626 u104 104),Z2418,Z2418⟩,⟨Z3295,Z7762,Z3295,Z3295⟩⟩,⟨⟨Z995,Z4592,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5594 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2655 52),(R Z6858 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4676,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1812,(R Z5704 u56 56),Z1812,Z1812⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6927,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3820,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1247,(R Z4842 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2096 121),(R Z5998 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7352,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z640,Z4100,Z640,Z640⟩,⟨(R Z1469 u21 21),(R Z5098 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2310 101),(R Z6503 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3195,(R Z7689 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z817 80),Z4372,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u27 Z1566 27),Z5383,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6728,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3322,(R (R Z7806 u104 104) u119 119),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1125 85),Z4732,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z1846 108),Z5771,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2794,Z6986,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z3863,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R u18 (R u10 Z1324 10) 18),(R Z4876 u8 8),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u108 Z2155 108),Z6067,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7374 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4168,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨(R Z2351 u38 38),Z6549,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,(R Z7711 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4468,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1608,Z5410,Z1608,Z1608⟩,⟨(R u52 (R u18 Z2545 18) 52),(R Z6821 u104 104),(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u71 Z1180 71),(R Z4769 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1894 101),(R Z5839 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2900,(R Z7007 u119 119),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z475 10),Z3891,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1383 91),(R Z4903 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2252 108),(R Z6262 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),Z7640,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4228,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1527,(R Z5294 u56 56),Z1527,Z1527⟩,⟨Z2381,(R Z6593 u119 119),Z2381,Z2381⟩,⟨Z3270,Z7740,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,(R Z5495 u56 56),Z1647,Z1647⟩,⟨(R (R Z2593 u82 82) u116 116),Z6842,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3449⟩⟩,⟨⟨⟨Z189,Z3759,Z189,Z189⟩,⟨Z1230,(R Z4802 u8 8),Z1230,Z1230⟩,⟨(R u37 Z1961 37),(R Z5870 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),(R Z7036 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4024 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z5057,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),Z6460,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3172,(R Z7661 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u80 Z760 80),(R Z4299 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1544,(R Z5348 u56 56),Z1544,Z1544⟩,⟨Z2431,(R Z6666 u119 119),Z2431,Z2431⟩,⟨Z3301,(R Z7771 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z1006,(R Z4608 u56 56),Z1006,Z1006⟩,⟨(R (R Z1734 u2 2) u38 38),Z5616,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u52 Z2662 52),Z6869,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1106 18),Z4692,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1817,(R Z5734 u56 56),Z1817,Z1817⟩,⟨Z2762,Z6971,Z2762,Z2762⟩⟩,⟨⟨(R u71 Z334 71),Z3830,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1251,(R Z4847 u8 8),Z1251,Z1251⟩,⟨(R u121 Z2109 121),Z6020,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2975 121),Z7357,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,⟨(R u85 Z1475 85),Z5117,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2317 101),Z6522,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3199,(R Z7695 u119 119),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z821 80),Z4412,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u91 Z1580 91),(R Z5393 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u80 Z2477 80),Z6768,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,(R Z7811 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R Z4753 u8 8),Z1135,Z1135⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5775 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2801,Z6991,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z396 80),Z3873,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1356 u74 74),(R (R Z4885 u8 8) u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2181,(R Z6071 u104 104),Z2181,Z2181⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7385,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4180,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1511,Z5178,Z1511,Z1511⟩,⟨Z2362,Z6558,Z2362,Z2362⟩,⟨Z3234,Z7722,Z3234,Z3234⟩⟩,⟨⟨(R u18 Z896 18),Z4484,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1627 u16 16),Z5415,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R Z6827 u119 119),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3742,Z161,Z161⟩,⟨Z1201,(R Z4781 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1899 101),(R Z5848 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2909 u104 104) u119 119),(R Z7013 u104 104),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z3980 u8 8),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u91 Z1388 91),(R Z4948 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z6276,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R Z7644 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z737,Z4244,Z737,Z737⟩,⟨Z1531,Z5317,Z1531,Z1531⟩,⟨Z2392,(R Z6606 u104 104),Z2392,Z2392⟩,⟨Z3277,(R (R Z7746 u104 104) u119 119),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z970 91),Z4560,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1652 80),(R Z5503 u56 56),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2641 u116 116) u119 119),Z6847,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3463⟩⟩,⟨⟨⟨Z193,Z3764,Z193,Z193⟩,⟨Z1234,(R Z4807 u8 8),Z1234,Z1234⟩,⟨(R u101 Z1995 101),Z5955,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2938 121),(R Z7335 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4040 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1422 91),Z5073,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),Z6472,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3178,(R Z7666 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z804 80),Z4312,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1548,Z5361,Z1548,Z1548⟩,⟨Z2435,(R Z6682 u119 119),Z2435,Z2435⟩,⟨Z3307,Z7782,Z3307,Z3307⟩⟩,⟨⟨(R Z1036 u82 82),Z4628,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1759,(R Z5639 u56 56),Z1759,Z1759⟩,⟨(R (R u52 Z2670 52) u56 56),Z6875,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,Z4708,Z1110,Z1110⟩,⟨Z1822,(R Z5743 u56 56),Z1822,Z1822⟩,⟨(R (R Z2777 u38 38) u56 56),Z6976,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3839,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4862 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2126 10),Z6056,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2979 121),(R Z7362 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4129,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1483,Z5131,Z1483,Z1483⟩,⟨Z2329,Z6532,Z2329,Z2329⟩,⟨Z3203,Z7700,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z825 80),Z4432,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2493 57),Z6773,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3352,Z7834,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1147 u82 82),(R Z4758 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1881 37),Z5782,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2805,Z6996,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z417 1),Z3879,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2197 108),Z6092,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3090 108),(R Z7390 u119 119),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4196,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1515,(R Z5187 u56 56),Z1515,Z1515⟩,⟨Z2371,Z6568,Z2371,Z2371⟩,⟨(R Z3259 u119 119),(R Z7730 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z4512,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R Z1631 u16 16),Z5438,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u18 Z2561 18),(R Z6831 u104 104),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3434⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3747,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1212,(R Z4788 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1937 101),(R Z5853 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),Z7024,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3996 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z4986,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2260 108),Z6450,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3142 121),(R Z7650 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4264,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1536,(R Z5323 u56 56),Z1536,Z1536⟩,⟨Z2404,(R Z6618 u104 104),Z2404,Z2404⟩,⟨Z3291,(R Z7757 u119 119),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z979 91),(R Z4576 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5545,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u119 119),Z6853,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3800,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1238,(R Z4812 u8 8),Z1238,Z1238⟩,⟨(R (R Z2032 u38 38) u56 56),Z5986,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R Z7341 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4060,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1426 91),Z5079,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z6488 u119 119),Z2276,Z2276⟩,⟨Z3182,Z7677,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z808 80),Z4336,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1552,(R Z5369 u56 56),Z1552,Z1552⟩,⟨Z2449,Z6715,Z2449,Z2449⟩,⟨Z3311,Z7788,Z3311,Z3311⟩⟩,⟨⟨(R Z1040 u116 116),Z4652,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1763,(R Z5648 u56 56),Z1763,Z1763⟩,⟨(R u37 Z2703 37),Z6882,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3603,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1077 85),Z4664,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1788,(R Z5689 u56 56),Z1788,Z1788⟩,⟨(R u101 Z2734 101),Z6923,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z293,Z3814,Z293,Z293⟩,⟨Z1244,(R Z4833 u8 8),Z1244,Z1244⟩,⟨(R u57 Z2067 57),Z5995,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),Z7347,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨(R u37 Z2294 37),Z6494,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3192,Z7686,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z814 80),Z4360,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u27 Z1560 27),Z5379,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R Z6723 u104 104),Z2464,Z2464⟩,⟨Z3317,(R Z7796 u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1115,(R Z4720 u56 56),Z1115,Z1115⟩,⟨Z1831,Z5760,Z1831,Z1831⟩,⟨Z2788,Z6982,Z2788,Z2788⟩⟩,⟨⟨(R u71 Z382 71),Z3859,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4867 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2144 108),Z6064,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7369,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨Z2345,(R Z6539 u104 104),Z2345,Z2345⟩,⟨Z3208,(R Z7707 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z830,(R Z4456 u56 56),Z830,Z830⟩,⟨(R u91 Z1598 91),Z5406,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z6818,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3701,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1175 85),(R Z4765 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1890 101),(R Z5813 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2829 u56 56),Z7003,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z462 10),Z3884,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1380 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,Z6252,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R Z7635 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z707,Z4216,Z707,Z707⟩,⟨Z1524,(R Z5204 u56 56),Z1524,Z1524⟩,⟨Z2378,Z6582,Z2378,Z2378⟩,⟨Z3265,Z7736,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1642 80),Z5489,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2590 u82 82) u116 116),Z6838,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3445⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4796 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1958,(R Z5863 u56 56),Z1958,Z1958⟩,⟨(R u121 Z2931 121),Z7030,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4012 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R Z5047 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),Z6455,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,Z7657,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),Z4288,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1541,Z5345,Z1541,Z1541⟩,⟨Z2427,Z6656,Z2427,Z2427⟩,⟨Z3297,(R Z7766 u119 119),Z3297,Z3297⟩⟩,⟨⟨(R u18 Z1001 18),Z4596,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5602,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2656 52),(R Z6860 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4680 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1813,(R Z5713 u56 56),Z1813,Z1813⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R Z297 u69 69),Z3822,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1248,(R Z4843 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2100 121),(R Z5999 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7353,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z642,Z4104,Z642,Z642⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨(R u101 Z2311 101),(R Z6504 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,Z7691,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z818 80),Z4376,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u27 Z1570 27),Z5384,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u80 Z2471 80),(R Z6729 u119 119),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3326,(R Z7807 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3661,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u85 Z1129 85),(R Z4740 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1848,Z5772,Z1848,Z1848⟩,⟨Z2796,Z6987,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z390 80),Z3864,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u18 (R u10 Z1327 10) 18),(R Z4882 u8 8),(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨(R u108 Z2157 108),Z6068,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7375 u104 104) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,(R Z4173 u56 56),Z679,Z679⟩,⟨Z1504,(R Z5174 u56 56),Z1504,Z1504⟩,⟨(R Z2353 u38 38),Z6550,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,Z7718,Z3219,Z3219⟩⟩,⟨⟨(R u18 Z888 18),Z4472,(R u18 Z888 18),(R u18 Z888 18)⟩,⟨Z1617,(R Z5412 u56 56),Z1617,Z1617⟩,⟨(R u18 Z2548 18),Z6823,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u71 Z1182 71),(R Z4776 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1895 101),(R Z5843 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u119 119),Z7008,(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R (R Z2906 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z478 10),Z3892,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1384 91),(R Z4917 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2253 108),(R Z6264 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3117 57),(R Z7641 u119 119),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z717,Z4232,Z717,Z717⟩,⟨Z1528,(R Z5309 u56 56),Z1528,Z1528⟩,⟨Z2382,(R Z6594 u119 119),Z2382,Z2382⟩,⟨Z3271,(R Z7742 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z959,Z4548,Z959,Z959⟩,⟨(R u80 Z1648 80),(R Z5499 u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2594,Z6843,Z2594,Z2594⟩,Z3456⟩⟩,⟨⟨⟨Z190,Z3760,Z190,Z190⟩,⟨Z1231,(R Z4803 u8 8),Z1231,Z1231⟩,⟨(R u37 Z1969 37),(R Z5871 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z7332,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4028 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5065,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),(R Z6462 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,(R Z7662 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u71 Z765 71),(R Z4300 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1545,Z5350,Z1545,Z1545⟩,⟨Z2432,(R Z6668 u119 119),Z2432,Z2432⟩,⟨Z3303,(R Z7773 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u52 Z1008 52),Z4612,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1735 u2 2) u38 38),Z5633,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2663 52),Z6871,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1107 18),(R Z4696 u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2771,Z6972,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z346 71),Z3833,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1252,(R Z4849 u8 8),Z1252,Z1252⟩,⟨Z2112,(R Z6022 u119 119),Z2112,Z2112⟩,⟨(R u121 Z2976 121),Z7359,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,⟨Z1476,Z5120,Z1476,Z1476⟩,⟨(R u101 Z2320 101),Z6524,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,Z7696,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z822 80),Z4416,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1584 91),Z5398,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6769,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3339,(R (R Z7815 u104 104) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1136,(R Z4755 u8 8),Z1136,Z1136⟩,⟨(R u37 Z1878 37),Z5778,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2802,Z6992,Z2802,Z2802⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z4887 u8 8),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2188,(R Z6072 u104 104),Z2188,Z2188⟩,⟨Z3052,(R Z7386 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u10 Z689 10),Z4184,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1512,Z5180,Z1512,Z1512⟩,⟨Z2365,Z6560,Z2365,Z2365⟩,⟨Z3240,Z7724,Z3240,Z3240⟩⟩,⟨⟨(R u18 Z898 18),Z4492,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1628,Z5416,Z1628,Z1628⟩,⟨(R u52 (R u18 Z2556 18) 52),Z6828,(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3743,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1202,(R Z4782 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1901 101),(R Z5849 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R Z7014 u104 104) u119 119),(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R (R Z2910 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z3984 u8 8),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1389 91),Z4949,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2257 108),Z6282,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3136 121),Z7646,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z740,Z4248,Z740,Z740⟩,⟨Z1532,Z5320,Z1532,Z1532⟩,⟨Z2394,(R Z6608 u104 104),Z2394,Z2394⟩,⟨Z3280,(R Z7747 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z971 91),Z4564,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R Z5504 u56 56),Z1654,Z1654⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z6848 u104 104),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3465⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3794,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1235,(R (R Z4809 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5956,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u121 Z2939 121),Z7337,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4044 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1423 91),Z5075,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),Z6482,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3179,Z7673,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z805 80),Z4320,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1549,Z5363,Z1549,Z1549⟩,⟨Z2437,Z6688,Z2437,Z2437⟩,⟨Z3308,Z7784,Z3308,Z3308⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z4636 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1760,Z5644,Z1760,Z1760⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6876 u119 119),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z4712 u56 56),Z1111,Z1111⟩,⟨(R u52 Z1824 52),(R Z5747 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2778 u38 38),Z6977,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3840,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4863 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2135 10),Z6058,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2980 121),Z7364,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1487 85),(R Z5134 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2330,Z6534,Z2330,Z2330⟩,⟨Z3204,Z7702,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z826 80),Z4436,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1591 91),Z5402,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2497 57),Z6774,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3353,(R Z7835 u119 119),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z4759 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1883 37),(R Z5783 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2819,Z6998,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1372 27),(R Z4891 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2198 108),(R Z6094 u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3094 108),(R Z7395 u119 119),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z699 80),Z4200,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1516,(R Z5188 u56 56),Z1516,Z1516⟩,⟨Z2373,(R Z6569 u104 104),Z2373,Z2373⟩,⟨Z3260,Z7731,Z3260,Z3260⟩⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z4516,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R Z1632 u16 16),(R Z5439 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2573,Z6833,Z2573,Z2573⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3749,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1222 u8 8),(R Z4789 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1938 101),Z5854,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2924 57),(R Z7025 u119 119),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3999 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨(R u108 Z2261 108),Z6451,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3143 121),Z7651,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z4272,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1537,Z5333,Z1537,Z1537⟩,⟨Z2406,(R Z6620 u104 104),Z2406,Z2406⟩,⟨Z3292,Z7758,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z980 91),Z4580,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5550,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2649 52),(R Z6854 u119 119),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3493⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3806,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1240,(R Z4821 u8 8),Z1240,Z1240⟩,⟨(R (R Z2033 u8 8) u38 38),Z5988,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),Z7342,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4072,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1427 91),Z5081,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),Z6489,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3184,Z7679,Z3184,Z3184⟩⟩,⟨⟨(R u80 Z809 80),Z4340,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u44 44),Z6719,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3313,(R Z7789 u119 119),Z3313,Z3313⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4656,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1765,(R Z5649 u56 56),Z1765,Z1765⟩,⟨(R u37 Z2712 37),(R Z6883 u119 119),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37657 ok37657)
