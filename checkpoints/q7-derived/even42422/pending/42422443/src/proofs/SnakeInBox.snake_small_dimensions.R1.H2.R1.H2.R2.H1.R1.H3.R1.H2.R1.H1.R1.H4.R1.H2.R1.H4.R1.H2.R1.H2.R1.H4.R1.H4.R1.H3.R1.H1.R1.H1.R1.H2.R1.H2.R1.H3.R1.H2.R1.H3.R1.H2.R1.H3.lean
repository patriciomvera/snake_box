import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 9371783742546483036184) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 122057804218462) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017710) (lf 8707745998485074772004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 92919001325701) (lf 878307490923020316) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607919) (lf 8265006138411358617658) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 891787498379329544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 8781713131959281877052) (lf 1040503) (lf 1040503))) (node (node (lf 6641530511650192507012) (lf 1116999922454822970) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639529) (lf 1062924286098300936) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 882783600880680974) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023743041)) (node (node (lf 52228882915343) (lf 900805697045331996) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 98417297195044) (lf 12953575583) (lf 12953575583)) (node (lf 16712081639) (lf 8781650059574266019860) (lf 16712081639) (lf 16712081639)) (lf 3506485))) (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 499761) (lf 7379481341585722294300) (lf 499761) (lf 499761)) (node (lf 5436465223) (lf 6936642379230459625480) (lf 5436465223) (lf 5436465223)) (node (lf 13577380161132323242032) (lf 1062939680603734052) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1278084) (lf 1026927928028200990) (lf 1278084) (lf 1278084)) (node (lf 1532083) (lf 9298167925027583557696) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 6051198666989325418510) (lf 15101239497) (lf 15101239497)) (node (lf 8523833451) (lf 1071964472044535876) (lf 8523833451) (lf 8523833451))) (node (node (lf 14429708439) (lf 1026930679290298440) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 806241099852414990) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 6051225691885624573972) (lf 6913040483) (lf 6913040483)) (lf 3195139)) (node (node (lf 4362313753) (lf 954862086713409588) (lf 4362313753) (lf 4362313753)) (node (lf 8657575985) (lf 98418102501424) (lf 8657575985) (lf 8657575985)) (node (lf 1117024664420122792) (lf 8191147086930162090010) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 107212585435160) (lf 13221666949) (lf 13221666949)) (node (lf 4228243471) (lf 9150485866255372320796) (lf 4228243471) (lf 4228243471)) (node (lf 62128917192783) (lf 8781343808202534502408) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056439) (lf 8191246178216592326704) (lf 2056439) (lf 2056439))) (node (node (lf 9731956873) (lf 1116999921246863400) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 9372026963314640552008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087635) (lf 8707556835206096961550) (lf 6376087635) (lf 6376087635)) (node (lf 114852675792889672658419772) (lf 1062971566440939614) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 1080981571400237142) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221977629) (lf 806241100255068180) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418382426180) (lf 8707601874500905631764) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244303)) (node (node (lf 55528894275619) (lf 1080987065535823968) (lf 55528894275619) (lf 55528894275619)) (node (lf 1859779) (lf 135802303152188) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 882790197950447642) (lf 16846282987) (lf 16846282987)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 878297595049787416) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 9150422825756193669166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531270608053633044) (lf 8707655911099364409352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389566517) (lf 8191237177614407335996) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465171) (lf 878307492533633076) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564839) (lf 1112479277041090568) (lf 1564839) (lf 1564839)) (node (lf 15101239453) (lf 8191147080333092323342) (lf 15101239453) (lf 15101239453)) (lf 115457138711704186634747966)) (node (node (lf 10537361557) (lf 1117019164512288870) (lf 10537361557) (lf 10537361557)) (node (lf 1135012671898730676) (lf 846775146571595802) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 846758102396534804) (lf 1892455) (lf 1892455)) (lf 3178785)) (node (node (lf 3154452519) (lf 9371648634557661675544) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 1112518863486812228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 138554573168868) (lf 7305703376888051138596) (lf 138554573168868) (lf 138554573168868)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 8855337958876459368472) (lf 11879653541) (lf 11879653541)) (node (lf 1646729) (lf 6051171642093026263048) (lf 1646729) (lf 1646729)) (node (lf 9372022478413690945710) (lf 8191246171619522560036) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 110512261243017) (lf 1080971123422527516) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030800529) (lf 9372026955618059157562) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038103) (lf 891787501600555016) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8707755023276515573828) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957683957892) (lf 954870336271843392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 1071955126732570632) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 8781541969884674048014) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 122608365592719) (lf 783713206245113886) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 846773490995847216) (lf 17114325179) (lf 17114325179)) (node (lf 15503794345) (lf 1071938083765469204) (lf 15503794345) (lf 15503794345)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 892989) (lf 7822230220953321111580) (lf 892989) (lf 892989)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 846773492338098224) (lf 16175177905) (lf 16175177905))) (node (node (lf 1216014783430647814) (lf 1144021518340046878) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33538930286613) (lf 9372026958916594040896) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295834777) (lf 7305577264003856629774) (lf 14295834777) (lf 14295834777)) (node (lf 16980599003) (lf 108860241739846) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 1135017070347386952) (lf 1677893641) (lf 1677893641)) (node (lf 1126003273486450842) (lf 891811142040076302) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 7305604288900155785236) (lf 15504023779) (lf 15504023779)) (lf 3326211)) (node (node (lf 1297089471254331416) (lf 900822189719748666) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 869299194305118384) (lf 1112519961656279088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1117024664285675688) (lf 7231970438291049119770) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 107214464483380) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 6862999530218191224862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884099144) (lf 7231862342004387381256) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056371) (lf 999895880608383024) (lf 2056371) (lf 2056371))) (node (node (lf 96766755192968) (lf 878304193596047406) (lf 96766755192968) (lf 96766755192968)) (node (lf 9002857884217955877012) (lf 9150621006130030886998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8255135771) (lf 6936714440123032567822) (lf 8255135771) (lf 8255135771)) (lf 16980599021)) (node (node (lf 10404369013426501156891) (lf 1026943873429831776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094074909) (lf 1112496870032703508) (lf 4094074909) (lf 4094074909)) (node (lf 15906676963) (lf 7305703368091958116372) (lf 15906676963) (lf 15906676963)) (lf 3391763)) (node (node (lf 6778429477) (lf 1144046256412147824) (lf 6778429477) (lf 6778429477)) (node (lf 11953940559313576148996) (lf 1071960077420576828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 8781541976481743814682) (lf 68727060930661) (lf 68727060930661)) (lf 3375445))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 9372026949020989390894) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 7305757404690416893960) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 891816085681651772) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801187861) (lf 1026927929504596020) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023591) (lf 846751500763291656) (lf 2023591) (lf 2023591)) (node (lf 123159933780124) (lf 7231970431693979353102) (lf 123159933780124) (lf 123159933780124)) (lf 1148555360443678910)) (node (node (lf 12684861595) (lf 1135039060579942512) (lf 12684861595) (lf 12684861595)) (node (lf 1135012671898681500) (lf 1062947928685772826) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 13208400238163494748198) (lf 8707745989688981749780) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326241)) (node (node (lf 11745435815) (lf 6641611576436974796824) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 108863664291910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324271) (lf 8781442902787499622436) (lf 69826438324271) (lf 69826438324271)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 9372026936926361485336) (lf 11879653513) (lf 11879653513)) (node (lf 1695939) (lf 7305550239107557474312) (lf 1695939) (lf 1695939)) (node (lf 62129856946225) (lf 999889283538616356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7379454317793297612932) (lf 878294296917508126) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564880016) (lf 8855337980866691924032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101255893) (lf 74775381278728) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 1062957271447371844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 1035935129564659776) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 74775381598216) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 1071934784022380558) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926621089889)) (node (node (lf 999903581552459918) (lf 1026907586123563038) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588751483038) (lf 882802288551682096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711983305) (lf 7305649328194964455450) (lf 16711983305) (lf 16711983305)) (lf 3359035))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 7315365925) (lf 7084387479601361141788) (lf 7315365925) (lf 7315365925)) (node (lf 6375989263) (lf 6051225685288554807304) (lf 6375989263) (lf 6375989263)) (node (lf 974931) (lf 846773495559323696) (lf 974931) (lf 974931))) (node (node (lf 113810124972175) (lf 878307491728326696) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593337380) (lf 9371900862525073948744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950489) (lf 8781316789903305113614) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 8781713137456840015942) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893333) (lf 1026937276360065108) (lf 10268893333) (lf 10268893333)) (node (lf 4362575931) (lf 1062947927880466446) (lf 4362575931) (lf 4362575931)) (node (lf 8634112179769926238370) (lf 8781343814799604269076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3383707)) (node (node (lf 1335331) (lf 1080969473349779520) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 135801498239024) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449960547) (lf 8707709964190497603610) (lf 7449960547) (lf 7449960547)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 123158389719136) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 8855301933377975222302) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 8707601867903835865096) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 8707863098672456384560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 82814444134824463330082835) (lf 1008913530592428078) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515699) (lf 9372063014101892137072) (lf 1515699) (lf 1515699)) (node (lf 1794203) (lf 8191093037137563779086) (lf 1794203) (lf 1794203)) (lf 139104664527037)) (node (node (lf 981886983952629915) (lf 1135030264486920288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187741) (lf 135799618797588) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 8781442893991406600212) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 125906229436549) (lf 6420169582758764707864) (lf 125906229436549) (lf 125906229436549)) (node (lf 954873085387358340) (lf 135802303545404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429788193594314408036) (lf 1071941381092147226) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 1116999920173121560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 8265006135112823734324) (lf 4362477609) (lf 4362477609)) (node (lf 1745045) (lf 8781496930589865377800) (lf 1745045) (lf 1745045)) (node (lf 16980549861) (lf 891816088902877244) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371454885892) (lf 1135014320561684532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 882803942382665736) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 8707709957593427836942) (lf 1826911) (lf 1826911)) (lf 70927023841401)) (node (node (lf 1548445) (lf 1144052856904466556) (lf 1548445) (lf 1548445)) (node (lf 4362592287) (lf 98416626499610) (lf 4362592287) (lf 4362592287)) (node (lf 15504007335) (lf 8191246162823429537812) (lf 15504007335) (lf 15504007335)) (lf 3522857)) (node (node (lf 15503515783) (lf 7084360455804573614104) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 1112518863621029958) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332567638062) (lf 846766895268331556) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 483363) (lf 8412426952121298173980) (lf 483363) (lf 483363)) (node (lf 1925315) (lf 8781289765007005958152) (lf 1925315) (lf 1925315)) (node (lf 70926084186193) (lf 8707863092075386617892) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10470162564) (lf 878307491057238046) (lf 10470162564) (lf 10470162564)) (node (lf 483379) (lf 8855401031261475225664) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 8781713103371979554824) (lf 15101255833) (lf 15101255833)) (node (lf 2039993) (lf 8781650085962545086532) (lf 2039993) (lf 2039993))) (node (node (lf 10268893319) (lf 1144021520621748288) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 693632411363393550) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 999877191192526862) (lf 6510338129) (lf 6510338129)) (lf 116061638510497148659695712)) (node (node (lf 6509813789) (lf 900815592649981998) (lf 6509813789) (lf 6509813789)) (node (lf 4362575921) (lf 891809487940640816) (lf 4362575921) (lf 4362575921)) (node (lf 16712081577) (lf 6936768489915630878746) (lf 16712081577) (lf 16712081577)) (lf 3522881))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 8412580074508629049372) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 7305604282303086018568) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 8707746005082144538672) (lf 2023669) (lf 2023669))) (node (node (lf 927828394321764486) (lf 1008913530189774888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996881045) (lf 9298167929425630068808) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253227672) (lf 6936669404126758780942) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2072701) (lf 1071978764487606352) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 1135023667417153620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124061) (lf 806229005626982420) (lf 4094124061) (lf 4094124061)) (node (lf 55531981545509) (lf 7231862348601457147924) (lf 55531981545509) (lf 55531981545509)) (lf 3260681)) (node (node (lf 15235063971) (lf 1080973871396290632) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 891816092325429308) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 882790194729222170) (lf 16040960235) (lf 16040960235)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 138551552508028) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 9372080983420424912926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 1062946277673500720) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 1116999921649516590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1112467182413004808) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 6936768483318561112078) (lf 14698569883) (lf 14698569883)) (lf 2089087)) (node (node (lf 1946378261) (lf 1117018065000661092) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472885) (lf 98416223846420) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369543845) (lf 846758099175309332) (lf 15369543845) (lf 15369543845)) (lf 3195163)) (node (node (lf 8412526037914533249156) (lf 7379400274593406222360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 135802840023108) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 999883788262293530) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 878288799225069596) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751783081) (lf 9371810779537410097204) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295802005) (lf 8191237149027105013768) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 103362683600956) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 954870335869190202) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543145) (lf 1112497968739041288) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 882783597659455502) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808625)) (node (node (lf 6375596059) (lf 837753103238774808) (lf 6375596059) (lf 6375596059)) (node (lf 4228243487) (lf 882803944261713956) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 999880487445594132) (lf 16175128805) (lf 16175128805)) (lf 3457327)) (node (node (lf 26940786647049) (lf 9150395792063801491480) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 135805524607056) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 846766898489557028) (lf 140203907735727) (lf 140203907735727)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 7822284261949826400280) (lf 11879653543) (lf 11879653543)) (node (lf 1646789) (lf 135804585246814) (lf 1646789) (lf 1646789)) (node (lf 8855513644349823500462) (lf 8781532974780047196196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92919001391241) (lf 954870333855924252) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030849681) (lf 8855301948771138011194) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967038163) (lf 8191246156226359771144) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 1062952874743267388) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 1135014320964337722) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 1062947927477813256) (lf 8120639513) (lf 8120639513)) (node (lf 105785658223678075989245982) (lf 891790796914212878) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023611969)) (node (node (lf 105014032031887) (lf 954848892573876252) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 135800692539428) (lf 17114341567) (lf 17114341567)) (node (lf 16175128777) (lf 999880489727410196) (lf 16175128777) (lf 16175128777)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 892977) (lf 6862999529118679597084) (lf 892977) (lf 892977)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 16175194349) (lf 1071946879858491428) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 6493920524759159963662) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 999907975236288582) (lf 8523833435) (lf 8523833435))) (node (node (lf 1253401) (lf 1035937878545055816) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 846775145766289422) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 6493947549655459119124) (lf 7181475939) (lf 7181475939)) (lf 3227907)) (node (node (lf 6510092317) (lf 1008905282241953844) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 135801497845808) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1080990369708572840) (lf 8707655920994969059354) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 107212988088350) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 9371846795140289593372) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192777) (lf 693629117995892744) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 8707755012281399296048) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 1135014319756378152) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 9372062992111659581512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255168603) (lf 8781343811501069385742) (lf 8255168603) (lf 8255168603)) (node (lf 14020102025499227553852) (lf 1071978765695696990) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 50031738707987) (lf 1117010368419266646) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311925) (lf 792714906264010772) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 8781388850795878055956) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260687)) (node (node (lf 3557105701) (lf 1117015862554853472) (lf 3557105701) (lf 3557105701)) (node (lf 1613893) (lf 999902483382517820) (lf 1613893) (lf 1613893)) (node (lf 1126030764565946594) (lf 891797393983979546) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260753))) (node (node (node (lf 13355901063) (lf 878300893584719896) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 7379562416274619760686) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 8781442887394336833544) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7852564565) (lf 8707746011679214305340) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 900827139937992756) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 792708304630841352) (lf 1564823) (lf 1564823)) (node (lf 16980385949) (lf 8707655914397899292686) (lf 16980385949) (lf 16980385949)) (lf 115457101795695841518534718)) (node (node (lf 10537361557) (lf 1135033563021803622) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401697948) (lf 882803943590625306) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808365639) (lf 7305793440084505690132) (lf 61029808365639) (lf 61029808365639)) (lf 3211553)) (node (node (lf 6912548903) (lf 6862900447727854010392) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 1071964475467087940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 792723699739787300) (lf 1957999) (lf 1957999)) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416524453) (lf 9371846792941266337816) (lf 12416524453) (lf 12416524453)) (node (lf 745551) (lf 6493893499862860808200) (lf 745551) (lf 745551)) (node (lf 1974385) (lf 8707755005684329529380) (lf 1974385) (lf 1974385))) (node (node (lf 6198790635083801870468) (lf 1116999920441557020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607889) (lf 7822320312737077985344) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430036119) (lf 999873890375827464) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8781541999571487998020) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 963877535526600768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 1112519958971924488) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 891790800135438350) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 855771350710796430) (lf 810734804009386014) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 846775148047990832) (lf 12819226783) (lf 12819226783)) (node (lf 16712081637) (lf 6493992588950267789338) (lf 16712081637) (lf 16712081637)) (lf 3473719))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 4094042149) (lf 8264952078723155656732) (lf 4094042149) (lf 4094042149)) (node (lf 7449731143) (lf 8707529810309797806088) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990128) (lf 8191201142220318539824) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1216014783430770703) (lf 878297596123529256) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 9298276011418640646208) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711852185) (lf 666610815545278478) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 8707863110767084290118) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410069) (lf 1144024269602144328) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 1112497969141694478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 693635711844433940) (lf 15772475619) (lf 15772475619)) (lf 3416479)) (node (node (lf 1297089473536049180) (lf 1008908580776837178) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 869299194305118384) (lf 96765613596720) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 7305757414586021543962) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 109964250185800) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756686) (lf 7305649318299359805448) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859795) (lf 1062946276331094064) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 466983) (lf 9372026976508780085344) (lf 466983) (lf 466983)) (node (lf 1827035) (lf 7231862345302922264590) (lf 1827035) (lf 1827035)) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 1035951072684589152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389107765) (lf 891811142442729492) (lf 8389107765) (lf 8389107765)) (node (lf 15369789637) (lf 792714903646765076) (lf 15369789637) (lf 15369789637)) (lf 3178773)) (node (node (lf 99517145063587) (lf 1144050654458658936) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115941660810297348) (lf 103362683437107) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194661) (lf 891797397205205018) (lf 7584194661) (lf 7584194661)) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 1008913529116033048) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 7084387492795500675124) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 846751502105542664) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 8191246184813662093372) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 1035935128759353396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023575) (lf 846775145363636232) (lf 2023575) (lf 2023575)) (node (lf 138553499271324) (lf 7305757407988951777294) (lf 138553499271324) (lf 138553499271324)) (lf 1148555360443547838)) (node (node (lf 12684861589) (lf 1144046259834699888) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 1112518860668239898) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 8781532965983954173972) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375401)) (node (node (lf 15503532199) (lf 7379481339386699038744) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 135802974240838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 792723702961012772) (lf 69826438291503) (lf 69826438291503)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 6862900449926877265948) (lf 12416524425) (lf 12416524425)) (node (lf 1794255) (lf 639585919246123016) (lf 1794255) (lf 1794255)) (node (lf 70926084202577) (lf 1062939679261327396) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7379454317793767399558) (lf 878297595452440606) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827497287824) (lf 9150485886046581620800) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868629) (lf 8707863076682223829000) (lf 16711868629) (lf 16711868629)) (node (lf 1693419988264583224) (lf 1071964470836330564) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5838725143) (lf 1080971125838446656) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 135798813884424) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 78073916162062) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926621089857)) (node (node (lf 999903581552427150) (lf 1116979578671136798) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 882803945067020336) (lf 1581121) (lf 1581121)) (node (lf 16711983273) (lf 738675006653104154) (lf 16711983273) (lf 16711983273)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 6493947543058389352456) (lf 7449731087) (lf 7449731087)) (node (lf 1007715) (lf 7305793455477668479024) (lf 1007715) (lf 1007715))) (node (node (lf 113811198713999) (lf 900827139132686376) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 9371909869724328706120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711753881) (lf 666610818766503950) (lf 16711753881) (lf 16711753881)) (node (lf 16846250171) (lf 1062958372301406278) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 1035944475614822484) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 1112518859862933518) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 693635715065659412) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 303139) (lf 1135012668878323776) (lf 303139) (lf 303139)) (node (lf 106115490054320) (lf 882808893070671932) (lf 106115490054320) (lf 106115490054320)) (node (lf 8255299691) (lf 8781496940485470027802) (lf 8255299691) (lf 8255299691)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 125357412974692) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 9371846796239801221150) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 8781388844198808289288) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 8781650074967428808752) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1026927929101942830) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 9372081028500401651824) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 8707601871202370748430) (lf 14967070931) (lf 14967070931)) (lf 16980549821)) (node (node (lf 981886983818403986) (lf 1144037463741677664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472891) (lf 1062947928283119636) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676901) (lf 792714906867990548) (lf 15906676901) (lf 15906676901)) (lf 3277079)) (node (node (lf 810740302977712260) (lf 6641530511643681980440) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026930679425286276) (lf 891820490371940420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 84670985928730) (lf 139104396091627) (lf 139104396091627)) (lf 3359063))) (node (node (node (lf 79791760605869319544422404) (lf 1135014318682636312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 8412580087702768582708) (lf 7583703081) (lf 7583703081)) (node (lf 16443416773) (lf 846751505326768136) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 999902477678149692) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237060) (lf 1144021519816441908) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 1112496869227397128) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 8781496933888400261134) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 1302559) (lf 702645114417414168) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 806241101328810020) (lf 4228341807) (lf 4228341807)) (node (lf 16040911047) (lf 8707754996888236507156) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 8486285992611741450374) (lf 7379508360984463310872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1112519963132674118) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 8191201135623248773156) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 876603) (lf 8855148809891132719132) (lf 876603) (lf 876603)) (node (lf 1925339) (lf 639585922467348488) (lf 1925339) (lf 1925339)) (node (lf 70926084186161) (lf 8781650068370359042084) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10470162564) (lf 954870333990141982) (lf 10470162564) (lf 10470162564)) (node (lf 417827) (lf 8412724209487914467392) (lf 417827) (lf 417827)) (node (lf 16711868617) (lf 1062924287440945160) (lf 16711868617) (lf 16711868617)) (node (lf 2056315) (lf 999906878006476868) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 954873085252239432) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 806229005224329230) (lf 4094124059) (lf 4094124059)) (node (lf 8657838175) (lf 8781713106670514438158) (lf 8657838175) (lf 8657838175)) (lf 116061638510497148122693696)) (node (node (lf 4362330137) (lf 837768496401563700) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567473) (lf 891811144321777712) (lf 70922862567473) (lf 70922862567473)) (node (lf 16174882985) (lf 7231916395095520575514) (lf 16174882985) (lf 16174882985)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 8855301932278463594524) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845519) (lf 693629114774667272) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781532981377116962864) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414786694) (lf 1026927928699289640) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702859460773) (lf 9371954905720602493000) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117010369560772760) (lf 7231817309306648477710) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889607277) (lf 1071986461069115472) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 738671706172063764) (lf 8389107771) (lf 8389107771)) (node (lf 64328745918533) (lf 7305649324896429572116) (lf 64328745918533) (lf 64328745918533)) (lf 3326217)) (node (node (lf 1351717) (lf 1144024266179592264) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 103359462211635) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 8191237158922709663770) (lf 15906726115) (lf 15906726115)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 139651064135806) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 7084360464600666636328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 46734814781461) (lf 7305703361494888349704) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 1071953476928258096) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 806225706286743560) (lf 1564851) (lf 1564851)) (node (lf 16980386011) (lf 7231916388498450808846) (lf 16980386011) (lf 16980386011)) (lf 70927023726687)) (node (node (lf 4093878299) (lf 1135032463510175844) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472861) (lf 135799619190804) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497435301) (lf 8191201126827155750932) (lf 130307497435301) (lf 130307497435301)) (lf 3244315)) (node (node (lf 1026919682161262724) (lf 7822122132363240767512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687899719) (lf 999906881429028932) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957302051044) (lf 1062934183045595162) (lf 131957302051044) (lf 131957302051044)) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 878294296783290396) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524493969) (lf 9371846808334429126708) (lf 97318524493969) (lf 97318524493969)) (node (lf 1761367) (lf 8707745983091911983112) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8707863105269526151228) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 1008913531397734458) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 98415418146824) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 8191237152325639897102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808609)) (node (node (lf 2080563215) (lf 756690508969213980) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 1112496871106445348) (lf 8523341871) (lf 8523341871)) (node (lf 16711999717) (lf 1062930883168305172) (lf 16711999717) (lf 16711999717)) (lf 3375413)) (node (node (lf 10920724719606218145828) (lf 7084387477402337886232) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 12013535312) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 7305793448880598712356) (lf 140203773485287) (lf 140203773485287)) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 8265006119719660945432) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 5460875831733246869512) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762365821102) (lf 882795695508586532) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 110511187435657) (lf 1008913529384468508) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751733905) (lf 9371846811632964010042) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 8707754990291166740488) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 1071960073998024764) (lf 974935) (lf 974935))) (node (node (lf 7822230220957885309074) (lf 1144021520219095098) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 1062924286836965384) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 8191246159524894654478) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590897)) (node (node (lf 122606218076303) (lf 1026906486611935260) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 1062939679261089828) (lf 12819325103) (lf 12819325103)) (node (lf 16175128745) (lf 8781713109969049321492) (lf 16175128745) (lf 16175128745)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 499749) (lf 7084360458003596869660) (lf 499749) (lf 499749)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 7231970450385677025328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1215997190170861574) (lf 1116999920575774750) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 9150666030031676768320) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 6936642382528994508814) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 1062958370958999622) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910037) (lf 1080973874818842696) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065261234) (lf 882803942785318926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6778806307) (lf 6936669407425293664276) (lf 6778806307) (lf 6778806307)) (lf 3260675)) (node (node (lf 6510092313) (lf 1080962876280012852) (lf 6510092313) (lf 6510092313)) (node (lf 106115691421873) (lf 999897535378866224) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117019166727536808) (lf 8781442897289941483546) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3293509))) (node (node (node (lf 1105927) (lf 107213659177000) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 8412724189696705167388) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078771784) (lf 6493992579054663139336) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056419) (lf 8781541988576371720240) (lf 2056419) (lf 2056419))) (node (node (lf 97316511015049) (lf 1144021519011135528) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759956) (lf 9372081006510169096264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 693632416530776078) (lf 6376087579) (lf 6376087579)) (node (lf 14020088513050675347516) (lf 1071986462277091436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404224882845128286226) (lf 1135024766928781398) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575901) (lf 846775146168942612) (lf 4362575901) (lf 4362575901)) (node (lf 13134604253569890156580) (lf 6936768486617095995412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293455)) (node (node (lf 6778331173) (lf 1144037460319125600) (lf 6778331173) (lf 6778331173)) (node (lf 55531042054213) (lf 1112511166368432188) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 8191246166121964421146) (lf 1941613) (lf 1941613)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 8855301942174068244526) (lf 3288719401) (lf 3288719401)) (node (lf 1531287650685190164) (lf 792708309798223880) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7852564533) (lf 8781532987974186729532) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 954870335466537012) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023615) (lf 806241099449761800) (lf 2023615) (lf 2023615)) (node (lf 16980287645) (lf 8781442890692871716878) (lf 16980287645) (lf 16980287645)) (lf 140203773386943)) (node (node (lf 12684861595) (lf 1144040762276560998) (lf 12684861595) (lf 12684861595)) (node (lf 1135012671898730652) (lf 891811142845382682) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 61029808136231) (lf 882786896194338836) (lf 61029808136231) (lf 61029808136231)) (lf 3244321)) (node (node (lf 6912532515) (lf 8264898033328603856920) (lf 6912532515) (lf 6912532515)) (node (lf 8486466157489772093634) (lf 1112519962998456388) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856897071) (lf 8191147092427720228900) (lf 62129856897071) (lf 62129856897071)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 11342749833) (lf 9371900836136794882072) (lf 11342749833) (lf 11342749833)) (node (lf 876635) (lf 6936615357632695353352) (lf 876635) (lf 876635)) (node (lf 70926084202605) (lf 8781541981979301953572) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7379382255801213173892) (lf 1135014318951071772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080969475564880040) (lf 7896107289032050409536) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122609976631495) (lf 1062924286098538504) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 891820486949388356) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 74775381041160) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 999877188910710798) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889525313)) (node (node (lf 999886538786652302) (lf 837756401773658142) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 846773494955343920) (lf 17114325167) (lf 17114325167)) (node (lf 16175112393) (lf 6936714446720102334490) (lf 16175112393) (lf 16175112393)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 7315267621) (lf 8412526031313100505116) (lf 7315267621) (lf 7315267621)) (node (lf 5302181903) (lf 8781316786604770230280) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 8707709976285125509168) (lf 1007733) (lf 1007733))) (node (node (lf 87420906365063) (lf 878300894658461736) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299797) (lf 9372062987713613070400) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950537) (lf 8191020979543525720078) (lf 16711950537) (lf 16711950537)) (node (lf 17114816747) (lf 8781650087062056714310) (lf 17114816747) (lf 17114816747))) (node (node (lf 3825410057) (lf 963886881576763476) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 135799216144398) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 8191048004439824875540) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 1297089473536049176) (lf 900825488254632000) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115624304824) (lf 98418102894640) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 846761397710192666) (lf 7449976939) (lf 7449976939)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 116561319952468) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 7379562407478526738462) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756680) (lf 738665111048454152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1859763) (lf 1071953475720052784) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 900827139535339566) (lf 1543675923) (lf 1543675923)) (node (lf 319511) (lf 9372063005305799114848) (lf 319511) (lf 319511)) (node (lf 1794259) (lf 7305649321597894688782) (lf 1794259) (lf 1794259)) (lf 16980598973)) (node (node (lf 102815008792731) (lf 1080987068958376032) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 81369229582356) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789605) (lf 8191147083631627206676) (lf 15369789605) (lf 15369789605)) (lf 3195157)) (node (node (lf 125906229436579) (lf 5829873772398985314328) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 103366106546236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389533805) (lf 999883785980477466) (lf 8389533805) (lf 8389533805)) (lf 3473749))) (node (node (node (lf 9740061028098481635332) (lf 1026927927625547800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688745) (lf 7379562419573154644020) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745093) (lf 8191201120230085984264) (lf 1745093) (lf 1745093)) (node (lf 16712114389) (lf 8707755018878469062716) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980732527781374738436) (lf 1080971125033140276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361316282518) (lf 846751504722788360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553096568988) (lf 846754800640425998) (lf 138553096568988) (lf 138553096568988)) (lf 1148553160883421374)) (node (node (lf 1286293) (lf 1135043458626453624) (lf 1286293) (lf 1286293)) (node (lf 4362592315) (lf 1071955127940530202) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 882786899415564308) (lf 16040911075) (lf 16040911075)) (lf 3408169)) (node (node (lf 15503515811) (lf 8264925054926368129048) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 999907980940656710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332567834702) (lf 7231970443788607258660) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 7084261378811794538524) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925327) (lf 8190993954647226564616) (lf 1925327) (lf 1925327)) (node (lf 70926084202545) (lf 1071946878650286116) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7379454317793767399556) (lf 837756396606275614) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080969475564830864) (lf 9371846814931498893376) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101255881) (lf 8781650052977196253192) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623416) (lf 107760730112068) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 84023517438318590189256710) (lf 1116999922857476160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622825) (lf 666610813599121422) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 8707863079980758712334) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 2080612377) (lf 864783497096069160) (lf 2080612377) (lf 2080612377)) (node (lf 4362592305) (lf 882802291974373424) (lf 4362592305) (lf 4362592305)) (node (lf 15369576617) (lf 8191093043734633545754) (lf 15369576617) (lf 15369576617)) (lf 3473723))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 3288719375) (lf 7822284264148849655836) (lf 3288719375) (lf 3288719375)) (node (lf 14966972615) (lf 6936669400828223897608) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 882802289357127728) (lf 811091) (lf 811091))) (node (node (lf 96217938911367) (lf 954870334661230632) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568007182266614972436) (lf 8855446071655795523656) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253227720) (lf 6051225688587089690638) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846119099) (lf 1071965571556163654) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876937) (lf 1080980471888609364) (lf 10268876937) (lf 10268876937)) (node (lf 4094124085) (lf 1071955127135223822) (lf 4094124085) (lf 4094124085)) (node (lf 59930162520133) (lf 6493992585651732906004) (lf 59930162520133) (lf 59930162520133)) (lf 3211529)) (node (node (lf 319523) (lf 1008916277358231624) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 882808889044140092) (lf 1597507) (lf 1597507)) (node (lf 909419) (lf 846761400931418138) (lf 909419) (lf 909419)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 131954482741360) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 9371954882630858309662) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 738665114269679624) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 999895882890199088) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1035935128356700206) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 9372081032898448162936) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 8781388847497343172622) (lf 16846151899) (lf 16846151899)) (lf 16980484285)) (node (node (lf 981886983952621714) (lf 1035953271707844708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399665309) (lf 1112518860265586708) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 7231970434992514236436) (lf 16443547845) (lf 16443547845)) (lf 3375385)) (node (node (lf 1026919682362613922) (lf 6862891440528599253016) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8412670170696942895236) (lf 1112497972765573188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639781) (lf 8707863086577828479002) (lf 139104127639781) (lf 139104127639781)) (lf 3408215))) (node (node (node (lf 9740205152083657170950) (lf 1144021517937393688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7583834161) (lf 8855301945472603127860) (lf 7583834161) (lf 7583834161)) (node (lf 14295802005) (lf 7305793433487435923464) (lf 14295802005) (lf 14295802005)) (node (lf 16980549813) (lf 1062952873400860732) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 878307492936286266) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 891787497708085256) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 846754803861651470) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 2080595991) (lf 711652313672171544) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 1112485875990003748) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 8781541973183208931348) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 1384489) (lf 8264952076524132401176) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 135804584968272) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 8707709969688055742500) (lf 140203907735783) (lf 140203907735783)) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370914) (lf 9371657643955939688476) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128657491869890) (lf 6051198663690790535176) (lf 128657491869890) (lf 128657491869890)) (node (lf 62129722499121) (lf 999889285820432420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1179780) (lf 963877533244899358) (lf 1179780) (lf 1179780)) (node (lf 417811) (lf 8855446067257749012544) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 1071931486695702536) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 8781713136357328388164) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 963880284506996808) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 693632415926796302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 1062927585975828494) (lf 8657838161) (lf 8657838161)) (lf 116061638510494949099438144)) (node (node (lf 6509813785) (lf 864790094165835828) (lf 6509813785) (lf 6509813785)) (node (lf 8657575997) (lf 891809491229130800) (lf 8657575997) (lf 8657575997)) (node (lf 16711753897) (lf 7305703371390492999706) (lf 16711753897) (lf 16711753897)) (lf 3178821))) (node (node (node (lf 1613957) (lf 3309953) (lf 1613957) (lf 1613957)) (node (lf 61026184060943) (lf 9150449837458353291292) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 8191047997842755108872) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 882802292578353200) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318991) (lf 1035935127954047016) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460757) (lf 9371972920119112007752) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867118911640) (lf 7305604285601620901902) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889558125) (lf 129750962896976) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 32437673631771) (lf 1008923977362178134) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 806234503185203220) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 738671708118220820) (lf 59930162274341) (lf 59930162274341)) (lf 3162383)) (node (node (lf 29139809902627) (lf 1008922874427998292) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630403) (lf 103366106153020) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 8707745992987516633114) (lf 16846266603) (lf 16846266603)) (lf 3178833))) (node (node (node (lf 10134610055) (lf 878287699444989976) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082833550) (lf 7822230227550390878248) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327135043605) (lf 792708306576998408) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566565) (lf 7305793462074738245692) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496403) (lf 1144021519413788718) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466535) (lf 806229004821676040) (lf 1466535) (lf 1466535)) (node (lf 15101288605) (lf 7305703364793423233038) (lf 15101288605) (lf 15101288605)) (lf 70927023726655)) (node (node (lf 33537051025429) (lf 1144039662764933220) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971869) (lf 806234503587856410) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705543946405) (lf 8707709960891962720276) (lf 134705543946405) (lf 134705543946405)) (lf 3277083)) (node (node (lf 1026919682362613892) (lf 8412417942723020161048) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 47833655336967) (lf 1112511166905303108) (lf 47833655336967) (lf 47833655336967)) (node (lf 138554573168874) (lf 1071941382300352538) (lf 138554573168874) (lf 138554573168874)) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 878300893853155356) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030849705) (lf 8412670159695316156468) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 8781532959386884407304) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 8781650081564498575420) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136316053) (lf 1026927929907249210) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705081) (lf 135798813491208) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 8707745986390446866446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 6375596047) (lf 810733704497758236) (lf 6375596047) (lf 6375596047)) (node (lf 12953575611) (lf 891811143516471332) (lf 12953575611) (lf 12953575611)) (node (lf 15504023753) (lf 1071938082557263892) (lf 15504023753) (lf 15504023753)) (lf 3391797)) (node (node (lf 10920724715757726105608) (lf 8264979098121896673304) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646791) (lf 16576938064) (lf 1646791) (lf 1646791)) (node (lf 140203773452463) (lf 882795692287361060) (lf 140203773452463) (lf 140203773452463)) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3260783) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 8855301930079440338968) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 5682236760618164142088) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762097385646) (lf 891802891542118436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 110512261177481) (lf 1026927927893983260) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607913) (lf 8855446063959214129210) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038151) (lf 8781541966586139164680) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8191246189211708604484) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 900827140743299136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 1112518859460280328) (lf 12416622761) (lf 12416622761)) (node (lf 123710025097375) (lf 8707754993589701623822) (lf 123710025097375) (lf 123710025097375)) (lf 70926889590881)) (node (node (lf 122606218043535) (lf 756691608480841758) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1062947929356861476) (lf 12819325087) (lf 12819325087)) (node (lf 16711999657) (lf 1062930884510711828) (lf 16711999657) (lf 16711999657)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 892965) (lf 7379508363183486566428) (lf 892965) (lf 892965)) (node (lf 5436465167) (lf 666607517010395144) (lf 5436465167) (lf 5436465167)) (node (lf 16175194289) (lf 7305757426680649449520) (lf 16175194289) (lf 16175194289))) (node (node (lf 1216014782356905990) (lf 1135014319085289502) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 7231790287708884205582) (lf 16711852233) (lf 16711852233)) (node (lf 16980599019) (lf 1071965570347958342) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910025) (lf 1117002671837872200) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150620029082) (lf 1112496869630050318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913024035) (lf 7231817312605183361044) (lf 6913024035) (lf 6913024035)) (lf 3318163)) (node (node (lf 1297071879068287000) (lf 864793392700719162) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115557171377) (lf 1062947930162167856) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664419893416) (lf 792718205402873882) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 107214061830190) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 9372026939125384740892) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513262256791076936) (lf 6936714436824497684488) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 891809491833110576) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 878300895061114926) (lf 11879456905) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 9150593984532266614870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586587) (lf 6493992582353198022670) (lf 6107586587) (lf 6107586587)) (lf 14020102025498824900668)) (node (node (lf 10404368998033204142098) (lf 1144031966183538774) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389140541) (lf 882803943187972116) (lf 8389140541) (lf 8389140541)) (node (lf 13134604257418382180388) (lf 7231916391796985692180) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3326223)) (node (node (lf 55528894308389) (lf 1117024658647875696) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 1062952878165819452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129722712165) (lf 8707755000186771390490) (lf 62129722712165) (lf 62129722712165)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 900827138058944536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 9371846805035894243374) (lf 4362477615) (lf 4362477615)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 882808889648119868) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1008913530995081268) (lf 46732801155093) (lf 46732801155093)) (node (lf 1368215) (lf 792708309194244104) (lf 1368215) (lf 1368215)) (node (lf 138553499271380) (lf 792711608333107214) (lf 138553499271380) (lf 138553499271380)) (lf 1148555360443678942)) (node (node (lf 1286299) (lf 1117024662070427760) (lf 1286299) (lf 1286299)) (node (lf 1135011022429913244) (lf 999897533902471194) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13208400242012121219110) (lf 8191237155624174780436) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277089)) (node (node (lf 6912598055) (lf 8412471985918548705304) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 135802840416324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574767) (lf 8707655926492527198244) (lf 69826572574767) (lf 69826572574767)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 9150593950447406153752) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 7231763262812585050120) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856946257) (lf 891802894763343908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7379454313395251101828) (lf 1144021518205829148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1080961229026295952) (lf 8265042170506912530496) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 1071931485487497224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 999906875724660804) (lf 2039929) (lf 2039929))) (node (node (lf 2080579607) (lf 1026927930309902400) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 98415418540040) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 1062927584633421838) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241)) (node (node (lf 999903581552459926) (lf 900806796556959774) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 1112492473865175088) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 7231862351899992031258) (lf 16175112361) (lf 16175112361)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 7315365937) (lf 8855247889082935050268) (lf 7315365937) (lf 7315365937)) (node (lf 7449862223) (lf 666607520231620616) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 8781496952580097933360) (lf 958547) (lf 958547))) (node (node (lf 96217938927759) (lf 878304193193394216) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 9372081002112122585152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101141145) (lf 8707529813608332689422) (lf 15101141145) (lf 15101141145)) (node (lf 17114816731) (lf 999907977518104646) (lf 17114816731) (lf 17114816731))) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 999897533097164814) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772442787) (lf 8707556838504631844884) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 1297089473536032792) (lf 1008911879311720512) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 106115624304816) (lf 96765614153776) (lf 106115624304816) (lf 106115624304816)) (node (lf 893035) (lf 8191201130125690634266) (lf 893035) (lf 893035)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 117660831580246) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 8265006123018195828766) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 8191093033839028895752) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 96765613834288) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 954870335063883822) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 9298276037806919712880) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 2056411) (lf 738668409583337486) (lf 2056411) (lf 2056411)) (lf 16980549869)) (node (node (lf 981871590655615122) (lf 1117015865977405536) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187765) (lf 98416223453204) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443613413) (lf 8707655917696434176020) (lf 16443613413) (lf 16443613413)) (lf 3227925)) (node (node (lf 125906229469349) (lf 6198808653873847435288) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276696404162) (lf 103362683920444) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8389501029) (lf 1062934181703188506) (lf 8389501029) (lf 8389501029)) (lf 3490133))) (node (node (node (lf 9740205143286557491204) (lf 1080971123154092056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 7822284277342989189172) (lf 62126769446959) (lf 62126769446959)) (node (lf 2007253) (lf 8707709954294892953608) (lf 2007253) (lf 2007253)) (node (lf 16712114357) (lf 8781541995173441486908) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371656237074) (lf 1116999922052169780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 1112492471180820488) (lf 1515577) (lf 1515577)) (node (lf 138553499222172) (lf 8191201123528620867598) (lf 138553499222172) (lf 138553499222172)) (lf 9408965512754617893054)) (node (node (lf 12684861589) (lf 1144050657881211000) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 1112519960179884058) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 891794095449096212) (lf 15504007367) (lf 15504007367)) (lf 3457321)) (node (node (lf 15503581351) (lf 6862999526919656341528) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1062958375723958342) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 7305757420083579682852) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 483375) (lf 8264852999531353325596) (lf 483375) (lf 483375)) (node (lf 1794243) (lf 8707502788712033533960) (lf 1794243) (lf 1794243)) (node (lf 62129856716849) (lf 90168544067620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537279621) (lf 878304192522305566) (lf 10537279621) (lf 10537279621)) (node (lf 434227) (lf 8265096213702441074752) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 999873892657643528) (lf 16711950551) (lf 16711950551)) (node (lf 2040053) (lf 8707863109667572662340) (lf 2040053) (lf 2040053))) (node (node (lf 10671562903) (lf 1135014321366990912) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 806225706689396750) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 8781650056275731136526) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 4362330141) (lf 864786795630952494) (lf 4362330141) (lf 4362330141)) (node (lf 8657575999) (lf 1112496871911751728) (lf 8657575999) (lf 8657575999)) (node (lf 16712081609) (lf 8781388854094412939290) (lf 16712081609) (lf 16712081609)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 8265006121918684200988) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7231817306008113594376) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8191237171017337569328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 783713206245908614) (lf 963877533915988008) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 9150593976835685220424) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008923978503880856) (lf 6493947546356924235790) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9372081034554964132026) (lf 1062971565098647632) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 1117009268907638868) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 98415821193230) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520101) (lf 6936714443421567451156) (lf 59930162520101) (lf 59930162520101)) (lf 3227913)) (node (node (lf 11208532131) (lf 1026930675867746376) (lf 11208532131) (lf 11208532131)) (node (lf 565315) (lf 891816085010481203) (lf 565315) (lf 565315)) (node (lf 1007723) (lf 7305793443383040573466) (lf 1007723) (lf 1007723)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 136352529252472) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 9372026940224896368670) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 6936768480020026228744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 8781713125362212110384) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 806222407751811080) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 738668412804562958) (lf 14967070875) (lf 14967070875)) (lf 1139548161054703804)) (node (node (lf 1286173) (lf 1080989267981631588) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 1071955127537877012) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 7305757411287486660628) (lf 16443547813) (lf 16443547813)) (lf 3162395)) (node (node (lf 1026913085091496068) (lf 7084252369413516525592) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026937276495052932) (lf 107764152664132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091621) (lf 8781650062872800903194) (lf 139104396091621) (lf 139104396091621)) (lf 3424599))) (node (node (node (lf 9740205152083657170948) (lf 711654507528044572) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62126769446953) (lf 9150449850652492824628) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 882780299124572168) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 1071960072789819452) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 900827140340645946) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 891811141637423112) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 7305793436785970806798) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 2080595983) (lf 810731505474502680) (lf 2080595983) (lf 2080595983)) (node (lf 8523341883) (lf 846775147242684452) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 891794098670321684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 26940786663433) (lf 8412526029114077249560) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 129754385449040) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 8781496945983028166692) (lf 132507192058031) (lf 132507192058031)) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 401445) (lf 7084306414808068325404) (lf 401445) (lf 401445)) (node (lf 1695823) (lf 6493920521460625080328) (lf 1695823) (lf 1695823)) (node (lf 70926083956785) (lf 8781713118765142343716) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1278096) (lf 1008913529518686238) (lf 1278096) (lf 1278096)) (node (lf 1482931) (lf 9150593972437638709312) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 5682263785514463297550) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 1062957272789778500) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 806234502782550030) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 1071934785230585870) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 6510092319) (lf 900818891184865332) (lf 6510092319) (lf 6510092319)) (node (lf 8657575993) (lf 1112497971423395888) (lf 8657575993) (lf 8657575993)) (node (lf 1117024664420122824) (lf 792718202181648410) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 83572547936280) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 9371810766343270563868) (lf 3154436111) (lf 3154436111)) (node (lf 16040714383) (lf 8707556831907562078216) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 891809488611885104) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354310790) (lf 1080971124227833896) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702322458773) (lf 9371981927318366765128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 693632413309550606) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8781713150650979549278) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 50031738724379) (lf 1026938375871692886) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575925) (lf 792714901700608020) (lf 4362575925) (lf 4362575925)) (node (lf 64328208785445) (lf 8191093040436098662420) (lf 64328208785445) (lf 64328208785445)) (lf 3211535)) (node (node (lf 55528088969251) (lf 1026943870007279712) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 103362079621180) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 8781532969282489057306) (lf 16040943843) (lf 16040943843)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 9371846801737359360040) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1531287650685304900) (lf 8191147077034557440008) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8389566549) (lf 882808886426894396) (lf 8389566549) (lf 8389566549))) (node (node (lf 46730922074131) (lf 878304193998700596) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466519) (lf 806234502379896840) (lf 1466519) (lf 1466519)) (node (lf 16980386005) (lf 792711605111881742) (lf 16980386005) (lf 16980386005)) (lf 70927023595583)) (node (node (lf 4093878293) (lf 1080990367493259366) (lf 4093878293) (lf 4093878293)) (node (lf 864795044787683484) (lf 806241100657721370) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9003074083391570215076) (lf 8781496937186935144468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326235)) (node (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 56629748359175) (lf 1062957276212330564) (lf 56629748359175) (lf 56629748359175)) (node (lf 138554371817700) (lf 7231916400593078714404) (lf 138554371817700) (lf 138554371817700)) (lf 3162463))) (node (node (node (lf 110510650499205) (lf 878304192388087836) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751783057) (lf 8855446060660679245876) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104419007622332438) (lf 882780302345797640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 999902479959965756) (lf 991351) (lf 991351))) (node (node (lf 117110136348821) (lf 1080971125435793466) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 1112511162878771208) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664121374) (lf 8781532962685419290638) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743073)) (node (node (lf 6375858207) (lf 864776900026302492) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1112497970618089508) (lf 12953575599) (lf 12953575599)) (node (lf 15504023721) (lf 8707863083279293595668) (lf 15504023721) (lf 15504023721)) (lf 3473717)) (node (node (lf 10920724719606218145800) (lf 8855274908481676066840) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 1071978769118249054) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017742) (lf 8191237164420267802660) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p33088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c76845778d1615da766c6651d990fae1de83ea87cf0ef41f34531878214c21e7c3bb079d0f5e1dd83d687ab0eec1ea43d387760f4a247c68d091d11de1dd847680bf10fc02f4f9d87763e72564c67f15913c261dd8f08a01717c427f88070fc720243f150098f3e1cd22aec5330412075a23bc04308ee15741eb5007886e10727ffc4cf1ffd401621a8f6a9017092c17645558fca202a2a5c54b0aaa1942801c3bb08da0f5a78fc6db0be100fe01f81d680af015c78f50018ac2168a78fc05905d93bae17f87828e773c7c0fd42558f2e1cea04ac3f50891024e049800d0129077633886d683ab0b3c31b8eeb0f0d00460ee801103a9017e02f825501753ffe26686509f973f2c214842b1d713f8e204808c8427084c176478f859e1e6c3c749ab863626aa3acc82d0eb11d9e7f187669e0712f42d48f030b3d3ff62d485a70a5215da7fdc6690dad3ca61dd8407006e3ca27f9c4d7030a3fca7fcc3bf08393fde1dd804307a50c9e15083269feb243448c86fb12293fce0a7801501711abe35786ea9fe33ed40d347578eae03b4415874a8ff7208c3fd4fef88aa19427d8cfb1084208841118e749f0b147c7c24fed874239e2409c8130c6d3fae01c816101a604227f4c31b18753f9e00b81d69fcb056c0af8d2a9fc7202439c474d88b213b203bc73500eb20b43a6400180ee000403a446b88ee11ac7e7474f90361d3a7f0c0cf02951f5e41187d69fbf07a412d432585420c927eec1291f723f6e0d38fd98eae20ac3b04fd780aa030405d4fd580aa00c4060808e9fa706bc7e8c7c70ed31e5c3b44fcf8b8216fc3284fcd873206aa7e5cfc91d4e10bc7514fc9884a108c7564fc7854e076a7e2c0cf01d514462658f4b0a213f0e35583249f8310747dfc3c10ca13ef618783a89f770c341d54fb988163e227dbc46d09d13ed640487669f67057c6ba4fb18442088c7364faf80aa030405c4fad877600f42ac83d29f57034c78b4fa981a6135c0a74fa78d1a1a24286475d90121d727d2c2590c1111d623a80d30082040a7d1c2a5054600827d0c57307f60fa27cfc00f01413e76020847907a13e6e0f18ec6900b1f944024f99882a106c2874f358d120e2479a46eb8d121baa202c037080a0f527cbc29f01ee0c24162432385420c8a7cac06f0e7b1cf441587328f771eec2074f938f3e1efa191c38706451cde40d8736900720b44014f9187060c441d8431d841a074a09ec299027a0c727c7c299063920de16b82d3031520d641b88349f1b13140c081469f170b8c1d84f89819e051a7c3c73f0f3f20b43cf4f8588e213a27c1c7ad10361d027c0c13501193dfe07382b28f2320dc3c846958cfe1a527bec1130fa53dee227872a9ecf0e2c7b34f5d8cfe3d727bcc2e302713dde2a486509eeb044c227847e9ee73cf41594f718f021cb639687cf08bd3dbe30f861b0c2a3aea7b6c2971e7f196c79f4f6b890e143a7b4c4670ca13d9e0f482589e7f19fc17b8f3e9ecb085417083b09ec7072459e4f61839237b27a8c38d0c053d0e3388f429dcf16642c985da8fa719fc32c8ed70d261f2e7a887d28f0707ec1678ee70ed51cbe397878285670a5c159472b8e561f2a7afc6890d4a1b9a3e5c7cb08c53d7622786931eb7118c7acc81f1eaf20c43e54f55865a3d027a9c29f06b20c1433a82c49ea320dc40e4f4f8cfe3d3a7a4c3010cfe3d223b7c80f0edd1e1615086b106551cc616787850e623d3e40e86929043208c4104f4d867e3d02164c29f05913d2e35286d69e9307fc3498f478ede203c4124f45853e0c141624f438bae1b5a7a0c3010cfe0a5c32d81c31e7f1a4c1588f3d8efa207a0c8c38f031506360c682e303213cee227872d0f9e118a3ccc72f0f313ce61c183b09e6f1f643fec80f0ff9204639888110c6d1d5678e87548efb20c43be4f358d621baa799c7310f0a0b3a3fbc8370fed3cc633c82c69e5f0fc457b4f2d83a6157a795cc4d07e23122769c2a11da53ca623683d09e4f0a8434486b10ca10b0e14f82c2858f0a7c1634f2586ae13aa791c13501213b4e3588ed29e4307140fd4f1f8fee20dc3b54f1d906e1f4a12fc6a50dd1097612e82e104bd3c6e0768f198f461d4640487509e2f13440a742c1853e0b02568c2a10d560ca21d9c2a106450ebe1d982d3075d2b3e5528acf0dee2b4278ac3830dd53c4e01c809a9e23121c1f34f0f807602723d0c81b0f413c3617083aa89031a142404f0b807205b404d4f09807a0f4a3bbc249059e1ddc411878887d30ef41f44f07807a02723bcc80f0ef13c1605c80bb011e0234090838b1e070c4c0f54f01860a0eb277fc3b70a7a0f223bac3b70a7a00bc1e447278e4e1dd277ec5b908393bee26986508ee720b43b94ef9847a02a276cced90ee53bde26b841c9deb00bc0fc83f31de701340384ef18422023a777c30f07613bb623e86370faa3bae41888128f5320ac3d44ee9859e1dec773c8370f093b96103808e9dc7014c0544ee1871e1a9476a4edf90561cf276ec82b0ead3b6e3ac8ed9905a1cfa76bc44f08f93b5634485090dd507ae34581eb05d93b4e1c4832a864f0e2435883268bfb1a242fe8ed183de15da767c5210a853b36178829703920cfc1584203841e080c1764ac98d061a145644a6186da0dbc5304ecb80c60fb2764c2f1065e0e8a763c5210acd27e617882fb13f1) (ReplayFast.packedGroup 6 0x1cdc7da806f03520fbc28a881509d213ac0c9846708de1aac24586510ade0faa875cd59019e05dc86f8ff307de1cfc3ac88151f1a39ca874c0471ab2436472f802d085a0fcc86f908d1b5a1ccc0b3903f9dbe3c5c0b98ff2837b43b47348c6b19da43ac8748e77086e15cc81f8e73086206f2877c38702a543a687590ed1cd231ac6768433037b43a486c8e5f07de011c6ac8129005a0edc06781771fe61cfc3a0874300ea1d6439087371f6a03b40758f8d036201b40d48459054e39cc0fa81bd0a2a10d481f84871be212d42bd81d8a1d731ac67690eb1ab143b66358ced1ab2436472f83f321d7437c874cdad21cf059c05050e5818e0272871c76703511536061854ca1c317bc2aa87449f73011c7dc50df804a011c84687350e661d6476f8fb8a19b1acc86680bea1bb05dc7f950db88da0fe41e850378772014c0bb8721206d436601e846d08060f4286bc4011079435628f84e6a1a71b3c23784ec842708141094137826e04cc1764fc18996147c27484eb08de119c364907d1f81434612780b6901702e440580baa19f0c2416250cd870a0c92865c3c5121d432628f84e890170e2c40550c782c6034c0a950c58306430e20e815321831acc19241cd839a00821cac7370e9e00040e180ea82ff04a4075800105e60ac43bd877f1e661dbc0bf81fb072a069a85fc179098a051a85ec42f02f2131428186db1cf142ee26384c92173118c85bc7cf0f6542d63f687cca167113c23e84631eae1f52858c66f0d320b0a857cfd9035142b6799876b03fd3bde7e78ef6a15718142bc8608a10f0ef484350a9a14206a4853cfb50e853c8e0198f22a14b04ac0d382f101d5019603282eca14310c48504fb982ee3ee405350a3819e03b2850c17d014d427e31485daa13b0f04835509b8906115a84cc21103ad425e12180aaa12b107c219841d0b7239da849c4ed02a642461c387f0a11f011c037508d825201ba41ec43710793c262a88f08a11715cc2d1508980760282843c5b9200d421621b84351cee39cc11e9080a10711ec22c84baa10310c40c080aa8397072c010507f86fe0eaa83ec5bd20f716ec32841018202040c33d82c2a0f305cc78b507787c608cc2b08602a0eb3ffc32885bd083941be21f86230b7241ba839c5b50f1541c60fa8070a01b415c73b50038b7210dc311900c821710c4801401b8036075a01fc03f05890416085800f020941be2a9853120d541b629081e30ace198c3fc87b90a8541ae2ec90698d9e3fe63648fff1ff21942833c54f0a923ffc27584e90d923da2801c181014d010e0219002a0cb10fc7d740378aa200da831c551206141861fd83d2a0bf010c2ad83d6a0bb0e2435886ee9eef153c7bb505b871a1ba282cc3fd10291ec62a187ed0f61415e2198fdca0ab10542ed50538ffa1d4a801c55b200541462dc86250bb5406e219901aa09f1d7420750438b72188c2ed5009a0120f1a239d04308d316f42dd846908e61942826c7230eb60512825c1c5079141262a981d6a08f116407650458f521cca821c6290aa2176a820c5df09ca0f5a81fc3ef204940f601c8108a07700ec04c50399dbe029a81bc73f014d40d601e80a0a0671564818c03d200540be2b3853b202d40b62b983e49def10ec77b502b846602a2814c45907ad409e02d8020a04b121c1f250238e521eea810c5af0f15407e80483c8a03b00f404d501b808e3be2298c1b90a61406620484bca02f1f943fc501588060f3a809c5550bdd4046069814e8083010423c83d6a01f10dc806c5730c053fce02380a68a9b094c05e45318a9a15b42984fdd808e3f2e12180a89f93011c0544fc38872018405f4fa1846a02aa7cdc20d01213dd6358838906493c4621d84351cee39a4782c23d1dc53b5e0c08f8d1d9300140534ec787fa0fa241ec57307d120c621c8061017120be76f882d846a3b8a415c2350151144621d851090470154782481b82b23f7204ac421012920663428f74902f1a0c7cd4815886a3c42409c6831d8d15a634185688ad71a0c2b545678d06159a1e3c3b7078d0f2e1db83ca879b0edc1e643c9876e0f2223ec68508f9203e3428ed68d2319fc34846938cfe1a4a23fc68508fd1b8e34086e28dc31a0437043e387720f8a157c297055d0ac614b82b0856b0a5c15a43e187720f82404c36d1d911fc61508fc28fd31fa47e547ef887a3fca3f4c4211f911e6e21b8fa08ee31e6c3b8474990461d223cbc8230fdd1ca63cb87288ebf1e5c3af47478f2e1d1a3c5c82d0f151c8641687208fb71fa43ed47cf8fd21f3a3f6c80f0fe11f96418881281a320c406847df906220ba3dcc8310fd91ede3f2883c822b202408a472390361c8a3d6c81b0f591e1e41587868e3f20ac38f47b590561f7a31bc8190c6d1ece40b86368f63205431b440f8f6e103a3c6c7b5081d1e2e3d9840e8f131ee420747878f62103a167c78d059d1d4e3c582ce8e931e2416747258f0e0b3a08ac753022903463a480d080171c9400547218e42002a394c72900151c8e391800a8e3f1c7c0054ee3885a3b8a01bc03707a510161dd840484bf1a2412f4f158d123c521f6c3bd07d90f961de83e49d970ef476546e78d121b9a4fcc2fd13f10cae150832a86530a8419446ef8d121bba374c6890dd1115e1df845687a30eec1e846ed8d121bb206cc2a501b10b1614f82c49da3)) (q (ReplayFast.packedGroup 6 0x404e20980b120211e268098788a14b00e4050508582e6069a7f6d0c102a5052e827814a9fc7030c7854faf826a3f8a7c2c3730eed3bc62999042977f10ac8394187830e02e25ddc02f0a7a0f3241dc053085a029a377c4090125140e0b080a081e303c4207c039072b05b4050417f899605b47c2413388063e72078c0f102fe2f045de805500620e541f780c1011e023409982130476026c37781671b5908ee7d7838b1fad08e621e81891f5d03c667680f11cd23bc4714823921fe36b211cc17f00b60e541f78d5921b2397c01683b717762efc0678177220239cc21890eb098a1d6c76e875d0eb2103c3a787610e861f848529085210242841f3823d047208ec027847b0f1e13f4281883b0a361a843704f11847a02aa778c17f00b60e541f78031018e3bc2078d10719da10b4029817f0062059c268809b018e38a47888e7302fa428439f87431f6a3fb427484eb08b203c2788c17f0062059c04d80c71c52134428f90c909d213ac2378f110e7e03c607880cb2123054c848814e9e23147c5de8bc11e22029c77c8fc102e6144473b40f182fe00c46ac90d91cbe00b41db80750f3e1c8407883cd03620a9c0e085331be208340ec510799da36b40bb8d59019e014c21690d91cbe029c39f8759028a00b410c9036a17b00c4872439582fe00c45de83951cd242f4060910387fe208e21c805b07d2208c1f350bda1fe42f2880c05b077a0ffc40a50d780b6435a87fc17f21fb00c48734ef988663be285ecced02fe0e54734805b077a35646d6817707fe2054739818d21d61d743a1898f018e42047148267075e29321cac17f00620e5485e8ced0182149a85ec17f217a031c7148053072a356486c8e5f005a059c26890fd1ce605f4850873f0e861e7c7da83c708b243fa87ed101072a13440b38053217a05fc0638e2921fa10b46ac90d91cbe00b48818f1702e6029c39f879f220b0f1c864c4592191440e2688167177a2f0400e80d7083a16fc28f90f8a2030e54268816702fe42f40638e291ab2436472f802d1cee08f4771873f0f3e0f1c22c84ed09d2102428f8e791ebe39cc36d8a42a1fb356486c8e5f005a104c87e8e7302fa428439f87430f3e3ed41e3845902ce43fe2748fed8a2a3fb40d550fd882600b4788873f0f3e0f1c22c8167219143ee76f90f48d230bdc34850f584863b8a85ec39502fe2886018852782ce026a1cacdad072a33b4377852693c30b9c12d46efa1b2397c1db8d59083e10f421f8e731cee43ac262875d0b6a103a293c17f072a33b47d780c100aa00c429381171fc5149e7d78fd70716030402a8031177a2f042048213011d0e566ac8dad21b2397c5dd8bbf024b05dc2168053019e00b481b80a70e7e1d043a180750eb21e7c3d68fb5214a43ac0a383e307c2131c2648527078e11743f286370faa1cbc23e812501d606cc158417f82fe0e520dec52b07d905fe0bf8013001a003c0de8d5918d604a486c8e5f177a2f041f783f31cd2205421c883d1ce60fa41f38e770ade12145108dad02ce134478b8153083a43e40c186b309321bbc4f08e78944305fc00690d91cbe31ac1f98e6907de06f421c83e708f620f473b8013102a39cc6ac90eb0eb21f8485e439582fe004c00781bd144239a421c83951b5a059c26890c5a18a3c5a860c18321810e560bf803b1be23564635812921b2397c01680cf21ea39cc87583950eb543d65108e6902fe00342894a2182fe003c6ac8c6b0252436472f802d009a423439a87390f3e3ed45108dad02ce134478b81730352145487a4a218e6a31ac026817f007637c46ac90d91cbe00b41db80cf04af06cc390417f837a095c0308439077a35646358129177a2f040bf8dad02ce134420e90cd030a39cc51083ef07d20f9c2b78485107a39dc87c8491093213b473c8f5f13c31b6c4f050f989d613a433986a70ca128860de825700c2288473b90f187fa20f2510c1bd02fe36b40b3809b04ae134421c83bd083a4334057809b018638a41fe8237144143360308439219a05420bfc1bd04ae018421c8d59019e43c487c8e7321d61d6c76e87370e9e1d840bf83ef107943e61de84cb083a43de26584870a3e0fb42fd850ca1e3356406781bd04ae018421c8e7721e239cc875875b1dba1d6439b874f0ec21f840bf83ef07ce11ec85e417fa1b2397c6ac802d18d604a4076845d01d62eec5df806f0002012402581c302fd43c60de825720b30184289c3bd20b1095e73481bd21e239cc21e84cb0a2643dc0b3818502a23c5c00a801d017e107412b85c1064943de73490d91cbe31ac1f98d59009a00b484687350f3e01d409483b71b5a033c39080eb03620a9c1e485330382076c6f850f1a1b2397c63583f31ab20134016908d0e723ed439a879f0eb206f409490eb1b5a059c268809b018638a487890f589d243ce22c83c6a1e314547f681aea1d7033c85f451398d6013486c8e5f07e63564016908d0e661ea473b842b07c211ec39a8075037a10f426590eb1b5a059c0c281510a2643b635883890dd143ae26581bd087a3564635812921b2397c01680cf01da116428f90e989ce143c28690958312097a0decc6b037a003c0068013007637c467690e9086239cc2659095044e39d2874cced21d239a40238d590252436472f802d177a2f048758dad02ce134478b815302e60e1c7f987410e86) (ReplayFast.packedGroup 6 0x26fe75983f1133e0aac1068e20937b26d44de83c5137d45ae284838f0dd945a60b880a094d7187430c8e3086730d141a4833914d5459e0238e7300e13b1e0308ec6a2cb00a480f9162a2af03f48ab516387ee00a40375161884e02a27cac427008e3e54054515f963e011c56f503d853e0a9481e515d8f7a11228adc7bd08953b5e76e8edf08623b5a8acc75d0f85455e33d82c6a2ab109c0555153884e11228a8c02d078d1a4632d8690a29f1cbc419514d884211228a5c42719b9452620d8413228f1a2c34485fea28b011c0385143a1023e3676d8f8ca28305cc23d8500a27f05cc2874ec99d92051a89ec05307c5437e0ac90de823f047c08b808c83d3023404781e9026d44ee36d84fea27305c404f51379dba051289ac05307c144ce02683e0a2633e4c1e34fb98252056406780ed0e963b7c76e8fb8a25f0034873512d887e02ea895c3ff0122127c1f3512983c607f2893c58b03ad44960358f48a247141478a46a98d4e1aa420e46e186f61b82890c00d002e076a88fc3f1088d44761dd841ca237196c349511586ae0eb2888c061221b10e405d509d8cbe0bec1a18f7e9dff0e342fc825e9cbf17d43764dab86ba3e5a3ddc427089236b405447478d4a1baa393c181098a1eec0534395899610ec20e412598d60252068c3ef01c2397c0688c69024a008c01683951841049662b81250f421f042108746824b0f242998421024a311c77f8c6f0c52410c2f08c7118e6147430984470e4e1ef40618edf21ea3032092caed15d200ec78780a10186055c0b3816d181a30d40928c208f5f115c734478d887642723a3c4470a3a31ca068c0d1083e108421284271c4e39bc6758253018602ec0a1c00d013903461f780d11c4e00a40a18def044e39b43a3853307921e843e0910d088d1d1e31485e1208639bc738851d0c26111c3de8edf0e4e030c7ee8cea8e4f027c27189c0828700ec6d580a102da355a068c04d07de03443a38143088e1f0439b90ff08a7103c6a241438a3a38c2068c04d00520edc3d2879d0f4e1e8439387a904aa1f041f183e121fe01bc0388447012a049c09681e30a3214743d787fb0b6a17943c6845308fa1f643ea876f03f606cc38f821d053a050c06847fb8c4220343fd87d70ace18d423e47af83c60edc2d7878d08a611f43ec876f044e07ea3a3c04d00520edc1e483c70a66198c88887470f7e1ef43e087a90e6e0f8c1f090ff00de01c43418521089e118c093812d03c61f243e687cf21661fdc3b7881703f62efc0d984c30e3e0a743d9474788b2013422380950a2a146428e860b222a1d1c39987a907c211ec3d785e3177e12fc2738e830d92176c73f9119882a445e7cc850d071e1ba23d7ce8320863a123a3c04d21fe01bc093819d21660f843d787471fe63584785817f018633ba88ac04d0e6a1eac87f806f07c2049c859511180520f240268535222a1efc3de87c10f521cdc1f183e100de01c434181e3222144562e58094a22716e42ee511185fe04441e3844f0792198c1db85af1dfe1e2c0fd876b0eda3c747ab880f08c6130c06f87e505361c8284ec5b9213a1072887d017102d443628e8e70a1df1dbc3bf5011a1de404281bc1fb206e150a885d093029d2f062658bc0a213106c2ed510789a213a2882c1fb1d9e40de3dc876c9cbf397c1f780e108063974712804d084240dc87f8d551e1605fc0618e6119d214648508dad088d43fe012908ca06f108439b87c1206d3e1e314803d0aa23e1a866c161202141ee01e855904120f5c00880ff014140de223851d1ccd3fb667684469f0f02841eb84e50bc139de26881529ce740e43994e698bc2176c353907a9cbf100c6334e298aa2410a6f8d0390f7936b63a387c69b57027406180a119d6055c86f81671b553566067903699db09543e34c6b8f5a1f025e0c43d0a1d03c61d78a6281c303c40ab80e118d62ef601880a0941b1cfc4fbc79f078d17ee2dc860481c303c40ab90a50bf6436472f80f102ae2ef45e08d5902b204a46d684d101c20ef40308439083a33b41f783e707d212142b78573102a43e473b8e73092212642768e791ebe1a9c36d8651141a19c433a83c501d227da676c5fb01c210e41de80f11ab205646d68ced09a210740788157001e3fb478b4ced81e235640ac8dad0bf603842688157077a10e420e90cd013602bc0618e2900c204a41de841d01e2055c5de8bc107fa20f41f383e91cee12142b7823721f212644f540e181e235640ac8dad0bf6055c883800f1e2e060c01d84d102a6436472f8e6907e601340948029076e423439a8df101e235640ac8dad09a2055c19287f1036618ec27684eb0e420b2425084a501c227ca2fdc0f102ae42942fd47bb8e8e1eea4f4c029085a0fcc7f98f87079117ee676804721b2397c01480f102ae35640ac81291b5a134487f8e69077a17ec3cf9107001e003401d8f1702a637c41c3910507de205441e8e730326428416b82e7022e1d04160873700da39dc67682610486070c4f4510581e205646d684d10252011c86c8e5f0052055c03787331dbe42848828e72a20f03c4806c157014117ee1de84d1008e436472f80290e6a1cfc03790a107de39cc28f8487086a143480683e50bf6107287fc0f102b236b40948ced008e436472f802902ae10b41f9806f0e663b7c7f990c982e6430678b800f21cd))) (q (q (ReplayFast.packedGroup 6 0x25ee1fb89a2891314540af8c6f025212241f780e112f625cc1d780c319e2268e02384271fda458a4bdc3a1032e38b40618cf1008e109c7f9873d22c512260af8c6f025200b424489730742065c71680c301c233c44d183f7084e07d48b3497393e203a450140899cc6057c6b4407d89c6005c33a86cf0ce619c436986690ca625ec03e8e63073a12bc244808902be25cc6b44089943e289451e8a3905560aa488d80890a8d12261d782850911287e5128a3d146a0bdc88d8f5908c925ce0ad8feb1b7901f6257807c83ab14840ea407d8cd21b4c33886cf0cea005c27186b90ce601f409185150a3e12644b9839d01c231bc73d89a307ee108c0fa844719da00024b9c123143e39d46468eb700522a344b987610eca3b7c39b90a100de343c1f98ea5151701845454973835a06bc0bc8972951b0114023804d1a1e2a2c7524a1f8246287c6378e7b07ee108c22387c10e6e458c0228047009a33c47368a8b88720f9a50fc1230ca6287c305902d089a1f143e387b70ed21c6c0d681af02be40e41d78a8d151613e408990b2a0730a2c1a48a6ca05b0fdc1f88c851926108c22587c50f6e1c6c36d8c991ef310dc8164a1f8c76194c50f83f707e2321464985a90b3e15cc3738c990c261b6c5548f5b850a0eba50fca1f075e376e14285a8943f26745468a9314da2a2c0af844f05ee3d6c88d49a3873a31bc2d483f70052182c22680110f7e1f046fa879f0e6e0f244d0c1c5000126765198a35078a28e24c2c30f075925ee25783ce92e7057c6bd8feb1b9d01f603e80a089130a2c2d443d58d2602263dc881e8103004470040178d9e19cc3388669010225cc0448c9b07aa1b3c0448c9b002e138c084c0310135022600b897301021b4c36786750ce619c408484e301123af2084c02300520f5c74f40898a2a048c4bd8d1d1d06122408480c31cb20ebc1cc8a251472287c0e3808892f7011c21389a10e6e1f0480a8e9f0e970fdc22341099e1e26144be897b038e388200bc9730246020436986cf1d0619d43398671002e326c0848f0b09123c3c6c38a2d1c420094155897d133a45b44d18167033e1d2c6ed8edd1453033c4de4a15884a185c22449a1a2c601bc74f83ef079d042664d81231d0612240848d871d7a28b44d083991cb2030c68e8a2909d2132c2688ec1031a376c0bc8519142d268675e8e83091228540618d1d14522682516c30f1ef20eb2514c167012e376c1eb90df07ee3a7a50ace831cb20ebc04482ab03f2296a4dfc2ab078a29ca4d0c4e909961344760818d1bb605e450a4109891200e40b68feb09d204246ed84cb01963b0485f81791dba1d840d485191d79005e4b986cf002e04d46c3401788121b3c3398671137e19a436986710ce61b3c33a808112e60f540918e83005a00c404d808f02ae059c00b804500aa016c6ed81d91a3a3acc06781771c4210b415580eb20721d2a1eac08500fa0f5474f85a90c16031c060862b1d7a34742d28573084e1584759805307e20f8c635844892e71b4c3678e830cea19cc3388973020a361c0af89a11452274c5168129193610142048e9f078a289a4d0c6d30d9e3a0c339867512e604146c380810ce20aac04449738d9e25cc36986730ce22684710916f02da361a8b8c177028945be74190151d3e08ac72c8167018e030c6ed8ebd193634741fb90de934302044bbc6750ce200424b9c6d30d9e3a0c33a86730cd23c2c6c3916f1e16361c4d0897701ca25cc27184bd081204a464d49bd86360512044c0111c41020636986cf0cea19cc3388669010202248b88031137a026a8b8c0891936405474f8f0b1b0e00947418489025245d439a807522e14066198899c937b138c80c4983885a44d24b9c97312fa039c4c140898112326c0438e83018e39641d78489073245dc4de8d86a2ef45dc8bdc9d7144a039c51a40899d06405474f83b70052022439a873300ea1d644de8d870252057c8bd84e3012e059c6ed80cf21d603ac76082ab1c4212e40ed848703623acc026871ea2f73a0c4e982ab211238828bcc427088d02260fa9175011245e40948d86a2f304148bbc4e30979022601483ef011201c24dec16d0209022602683fd1d65020636986cf0cea19cc3388669010226f404490151d3d02267418489011145ce0c08ff28913057c0ad8d871fd6376a044c123193645d439b87c10e723ed43998edf06263a0c04483ef1d7a326c24480c31a3a011c21380a72142111c0bb8ec10a2a376c265816709d112260918e5901920e6424481af034e138c0b6851902e604e4760811b178112261cc81af0a2a146427484cb1d81022664d812322ea1cdc3e0831322e63af48bb8089091145de39b87c10e663b7c14280c31a3a011c21380a7088e067c8bb44899d7a3a0c72c83af07322a3c519851902da3b0409c8489096945de519817702ce376a8bac1f5000245ce1fb8ebc937b1b3c0408c9b024607d436986750ce619c433489bd07de000439a8075202a3a7c0148f0b1b0e048c741815f22e33a0c8b6916f85563c3c710516d92fa03ac0b380cf1bb526f64de89bf879e3a7a4decebd19360c4c09181f507ee000439b87c1011212d408d8f0b0271022628a851f088e108c76040818da61b3c74186750ce619c475e808101120f5474f8083026a361c0af89bf22023b0428c89bd09c626044c183c51309) (ReplayFast.packedGroup 6 0x1454748860b089a030c3de87a90f8a15543138e9d084a0a044cc91111d1201341f185eb13763fac1c1843d0dd93fb674f8e9d032e263c8b589bb0db6147c74b4feb9d3a26ec8b580bd046616d42f84fe784a644b24bfc04721fe25fa549c70315253eee0068fe69f2b1d142aa85f080e701cc03b80ea9eb3109c02384491e7f33b4038497f9ad205dc79f40b79d22182c0fa828904fa084463d80b719fa109c14382091d3e380428e80270896011c3de87c11dbe1cdc7f9806d02ee04a40cd81951b7a35a40b0897e816f02740068039221a02ec05b8d691d1210f40b9812907ea027c74b800102ae14648714f3f82c236f2205cedf1f9502960bb81ab0ec61d843ac8edf015602942058005028d3c0e18382c09ceb018441e4ddb817202ec0b9823320152b1e21e80b8953710e43e287bd0aaa1ed427f84fb02e611ec05f83ed046615842f94a978846112a546c2431f2929f621284231d3129de14c83750f1d29ce0f185698a4215a2537c4250c1e112a51ac42d14692976212844894b716b42d987b0947b154c8214a3980a63b7c3d4907701510aee0eb801103720aec3284a3780520fdc1e3423b80aa03040f4cfd7047607a251ac7a91dbe014c89a80a708f644fa50fc41b0ba613b2507c04d07c527d612a80008e9b1ae43a6446588ca35f24dfc5530bc11d9e0fc80008c5f0ef41fc88148a1f018425cc3bd102911962108d75084e32c403084230a26119224ec3fb1fed11966bc84251b011186232862f08c111f6089880e80cb018c032441f871e0552202c167220d0aa628e80e08113020c18981388103398c1108e3880fb101400b86cf0ce619c4369808100fa0aa420f9015004a036c73180c3011233f4094851d073a011c0d787672119107e80a8e908553031c80a8c7a80fb0204202807d002e1b3c33986d30cd20aa420f847d018e127421380c3182d12760618c170a3a0e740af84470f7a1f1c3d48769035e06ac091817d0972324c23d8487226a321223ec0c718dd107e0638c8c85530aa44df8081080a01f400b86cf073a057c0948a1f035e069c28d8173093a107c507842d1d6e11f4265850e893b19a433986cf00fa101404089bf0552057c0948017073a287c0d7806901b619d433886d3093a12e451689f4943f1d9439b90ff008e283a4fac39d143e1c444fa8a76943f287c53a89f5855627d47094a1f8512004470982ab14e6071452d449d893a283e0618d0e893b11ec0168047211a1ccc76f87a921420f8423ecea5090e3ada154c9bf080a0204131807d002e19a4016839d02be04a428e81af1f6a1d8c3e187a30e7201d422383c9078e43fc000842308b60014024804b038a03ac15481fb0ed61dc478e882908fa446c5638ab7093a283a502c1290a3a27724f8c8290d2526fe0408405002e1b3c3698e75005a04a428e89dd0237030c6784081880a01f400b86750d9e19cc33886d30cd20fbc1e780810236031c63784b587ee038208dc017073a19a436986710ce61b3c33a801700fa10141f783cf010218fc1f780db02360a241458011140a14744f889bf1c25046e25e84b502363c0c2d482d3010604e2502ca9b078a2a5a040c3ef097a12d408d80c71cc6036c516813906263a441ce851d14e20aac04049f18022384c1558a7d038a29724f6c4cb086a14324efc2851f752776023842713b73fb403744899b5a112a202c0170d9e1014244851d13bd267602683f300dd122620286cf0da6276c33486d30ce219cc3678675002e01f420289dd0ca612241ce89f1075e29c454f82f5133a27b415a49f18d9e005c202839d02da27c24fac209002127c60ab8167018627c46978caf13be109c0bb8ff3214e06aa4f6ca7103922a6a4f2c1fb1e8e1a4a244ca0f13ea122419f8a0489130bdc1d7827f050a098c4f689e50386078424449dd93ba025c0b683d71ad1277609189db02ae0e740d78fb50f8627744ef4a03866a2a024eec9dd075e2a5c54d83c5089a187c0b68d4e93bb27741fb89f182da031c61549df82da35ea4eec447084e030c0b68cae93b705b46ae440580fa005c36786730da613a48528404933b1df44ce49d785160eba4e8c44f08c5267640f911a92e70e044c2448983f643bc15a44059aba0e7426584d11afe34bc28d815b02f228dc50b81058702063c16b83ac80fb005c33a86cf0ce619c436984e300fa12244b980c7020a35741ce84051ad20ebc4ce834914de29cc1e2840914d92676204899c92e7031c1d7897313ae0e847164973a2f625cc07289d093af057c1ce917a891319cc33a807d002e1b3c33886d30cd212224e9c61f089927460718a6e92e725cc4eb49a3877a401a244c4e3202a12224bdc2ab13a51226082848912f614544d189d313b627744ef829713a2398c63783c50a3e038473d8423088e1f0439b8001038e3cfa4e8c9d305ee0e7415589d7075e09fc142826313a2273c0f0911b1e8e07ea4d1c515025231bc63d839d0a3e323464984231346111c22583ef0c16187c4ce8ddb18c1268e3df87c70eb21da487581ab219230fa4bdc5151aba35a4615839d0a3e35ec6bf83f70846111c3e38769035605cc0bc90c11a5d12260828515011212246ae8c2b134627c40618d7b12f632ba4f8c1051aba0e741d7834913e1268e28a81950a3e35ec6bf83f70846111c3de8edf1fe632bc06182211a9d)) (q (ReplayFast.packedGroup 6 0x28827dfc0f500413e6624383fd1ef13dae03090f09e37108c8c34bcb808e4282295c41d0a070efc7df416182c239e20e0c00f002643120b0c1611cce0fdc28185150a3239fc265817f1ac207046da816709d2116451b87a704aa43fc023804d19ea39c421e81851ed5070628185191cfe05fc6b0812902c2399c01480cf02b2070422c8f1b146d07060b08e6707ee140c28c8e7f02fe358486f8cf502b2033c09484cb0a2a00a41db84e90a5643fc399873922ca1c7c3a880eb2312070404e803b1bf114ae022804d1f3239c2281c1611cce140c3a587bf0f3e28dc22c852b1ac22f3c6da8bcb02fe39fa5e7c16d01a6134484990cc9797058473385030e9614ac3df879f146e0fdc01483c90cc61ef43da83b717962f3c26281790f1613f484ac4ff0a46113c35090b88a57058473385030e961efc3cf8a3708b21f0439b875907ee00a409490ff13ba01140268cf51ce210e47cc8e7f0a5613446da86a782b243aa295c3bd02c2399c22c83b717a22f3420e85ab0f1613146da816709da13a435383fd07ce0fa424284990a5619444ec867513e703a44f94f99877a10e4265851f090e10747cc850d09ce43dc84a462f888e140e2138423084233d473f90591ce111d60618fe682c300f4070816107ea436c73841618c5e463c6da8f0701c2058471880c319ea011c23a87330e6e3b7c3e090a1088e39fc28a816709ae3eda23acf0702c238c40618cf5008e18bc8c78db5007a43fc2818d6082c318bc8c78db502c2418c74180e10c3a11243e08737000207e48198df882c3048c0948d6102c211d2317c0e1084e108c2108cf51cfe18bc738518fa31e1ef476f8f0720c63a0c86e8cf50186088c71851918252428e0ac90a2a31f3c1c8318e8301c211242238a6b018633d428c90df1cfe05fc6b0462f80c218ba8c6c4250c1e11228c5c6030c020e3c2e08ed4879f15441e7426d8f3a1e9c3d08edf04aa1f04054807104da11228c4c53302ae025c0b38db5019e1c7c07581b1054e07040ed8df8a30f1464223513587e644d2860c03d08da0f42854c1672181181e0be90a88c03181c20a86009e7b45cc79e869082970c6c2da814aa30b1bb479a838306c9460e332833522fd11f627a847ca303079c2f28812a2ff0724158469585fa1a528bec471058945ee03581fea2ef07840fd51758cc20aca8b9c65b056145be182916d8cea0b0a8aec38d0dd944fe1c2832a9f2b10cc7ca512d8a6611641e647498c4a444a027c04f00a21d22886c3810759408e18582c4947310b451c4f458cf603fc7a2421b870a0eca10cc2190436408a428c6d50bb9084e4288020823f023c08f82129f0300cc7c0476786260bb205bc17109d502063b38c7b006245a405b8080a1f705c484450c98da61942789c061004102d605a802092ff3b7c41547c382c23c4a3b3c7c3016e01a4064897f1b7a1d9c700803b0a4d42fe01d90e6a11b3b7c8ae497f816e38e43e18cfd12fe398c2078d69103705740bb83990252206a4dec43122e525fe0b8897e9037206c0d390a71fe51f0e05b8e3912fe055c3e185150c163a440b88e63073205b44de8d69089a41160948fd2a00f106430449bd9d2202dc1f783f5200d25fe050803b12fd1f0e3e1817312fe00ec05b8e390142055c0b8816d02ce398c6b48dbd073204a406781a70ec61d644de47c39d2225fc01d80b71c72182c050815702e205b40b38e631ad236f41cc8129208a06bc3b18fb50eb21f0c875844d1d2e0fd482c8e88a08b3a4405b8e390a323a5c82c8bc11d123ec423d804d07ea0f8482290fea00f401c74450778626085281fcced0899401e73a862a9e7f01341fa8f3e9fdb10e4030883107ce05cc7eec47b09f90b9e17382149e7f3cfc04a497f8ece380240ac30905811d9e05b840b843e38e2062c1290ecd02de205897f07de3a4405b88151d120fd463d80c51fd9205674883bd12fe0fbc2058061102a3a5c211843907d215843058fdd0c4e3a7474f86db08962a6e03087c51536155420685ec88173a443058cfd200e31ec3138fdd081540e674b9025886a40927cacf95015140b624389ec8817109c2258e9d008e102c3de4fdd9fba3a42803d00719f9402e02d808ea00f25fc1f78e91016e182c0638031011e016c74486271d3a3a7c28e842708963fde87d87bc92ff3a447fb860b12fe11227fbc425084e108474e8cfd1d12260612980c3222125fe74f897f18f63fdc74889810f8e1da48038e630a3a0e740d7812902da35a27fbcff71d2125fe204897ea00f3a440b88ff78142003c0118031007231ec6b4809f018633f4213804721be42346de903f0e6526067488157130205cc7fb8d690142008c0188c7b013e030c67e8427008e3fcc39e908c9fef055c852498182ae26048528d689303055c0ac90c11b7925fe748860b1302030c67e84270892030c67e87bd0f823b7c39b897e9fd7013c0bd80a69303260474889b51fbb147474f4e739ce601ba4c0ce91016e182c28a8627089a1ef43e08edf0e6e260467e8fdd19fa3a4474e842512ff031c63d80471fe6428487f817302ee25fc74b8d691f5236f27eec515089a1ef476f8e9d084a3fac7ee8c7a9fd7145422687bd1dbe3a742128feb1d3a01147e54981816e030c4c08c7b1fdb01547f5c031011d26060618e9f0c4e3fac4d6839d1fda398c0b889809fd7) (ReplayFast.packedGroup 6 0x479e11191e6a1ef05b4276471fa1ee0e5206fc0df0e3d479e87d822118dd3b1e21c8ec68fff01343ff4f4f8fee3d3a3ffc029012a3cfc3df87bd0f8207dc3cf87a90e6e0f1c1e48a0f226643fc331881313a21f3c3ff51e59d9e204c3fb87ea8067030402a80329f3700d42048f9a93c30b8c4f0414b898a052a8f1c40923c308347ea51df874214740d651dd853e0a8c0ec51db9bca37a46c58bef0b5a46ca8e9c421084639028e6c43d238f10240f4409982d602628d8c3a1151d047e204811ea35f15845f54f2388123c8a7e6c5ad233d266620489989f1305e45bf4e7582be3f325f8ca150ac21f142aa8bea97df108c28c844497d716d48d84b7f82b63f3209ac13516fe2e7c5d18afd07e62faa5d1c3f707e22be25cfc439235d2dfe09a83ef16fe2fe45d18fd5041a08b45c14b7f8d1a1a2c1f7805507d60fc45f88b9f1faa08341168b7e93cf05647c44135878639d416f82d105ba18fc3268bef17ee2e8409a8afb07e62fa41de80611f4600ec01c8b810abe08545a7813903f214f409489e6826b2fdc326863f053e0fbc1e18055018200c47ea808d1f46042409a820d169e2e042af853d239a23a25f7c3ef07ee0fc45f78b0315ca2bdc1de80611f4600ec1168ade97df193431f83c300aa471c5f780c100623f547d1820d16fa157c29e8852a38f01541de80311f4539d673a91c72386474a8eac2370be1474e8e991d4a3b343ec8ebc22f01c1475675283f319192f3e23890fb179d474e11191d2815b00540b38f17015a026a8e9cc5d07e638fa8e8c471179d473e08b80d51e2d4736155817101c1472e1d0851b0355472628f84cb02e213a28e3c3f107ee39d48e18c850446316a8e2c16709a213b28e1c0c11ccd47062d6904ea37b2a5c8d9d19f0f791e363c68a969edf057c0d74e7580c246cc289843907de01841f4856f0ac239d41de91bd1edd1d5e09486a702b2033c3ab4f6f9c963adc1db8f6f2373087c7094f6f9c9646e47b78ebca3733aec2da8e4b046e10bc3c484bf21f6107475e862b075e03842e186ad073a46e227ec179098a13f2827c4c5209e1a9a8dec223237a46fe1138de2a37b43ec8ddc22901c146e636d8aa8a36f059c2688150a36b124427651b3a3660fdc21c83ef00c20fa42b08e75236a3184631860f084a144c62f8519152e2a6c36d8c64a36b0fdc21c83ef00c20fa42b08e750446326428986170b6a324c2128a970f8a15548d851b387de10e40f451b1846e17ba0f4c055018200c40f446d3a18e13a43698ffea18f13ac277846f1ffd0a4626890c6839b0e740d540bd849e02f41c08290830f07440e6401b801e006a02ec05d030d46be345868d00c20fb28d6c5e1143e177a8d5c4250842321a8c7c6d5231d46a634583eca34f176420d84e6a34b10ac8994f519ea23c6a8d1cc2718761a9c64551a18846467e2628786a33b04a487f800501d5466e31489be829313140bc8148a3330a7c1508366a32f0a94150815288cb1094232519587e211228a6c3f12299464e28e8036a31f214420d84ea952f146454b5189878e461e7c9844ca30b106c2ef517387de12e28b7c6291f554596009801f03a5455e20a85dea27b119c27651358d1a04841764f1f885e3c7a393c4310e4d35662168d58a2573d7c8c2511b87ee459287bc43521ed445621691349e7b0bdc79e50eb8cae1a4a7dcc0251f7143561829114a19b0bdc8b9509f885a44f284dc2f72235134e269909a8a9b10fc2a64f4586ae3d1284cc35922dd420601e83d09fbb0c248ab4dab8cea36aa298c5bf0a613ebe20a85dc9f571b542f04f679ea2112201fc03f00213d467c983c89dcb168c2d4912b0aed3a161f880e09cff14cc84f4e798daa31ca019c0331f5d1ca67a885fe853b00d484c429b884e0edc14e829b008e0fdc01484490e521f1a738c7510015399e018809c9c6304a40754df982c63eaa6dac04d22c5358621083f5141d33d626590d498e713440b484ec97a300d47724bcd884e3b7c84b4999826e0242317c53320a100de01b8161081231ca01bce79230e36d43178cf502ee00da317c62f2102461c6da816118e600c45e88bcd00aa023409a8d61047610f473f898f9e361e368ac86a6806f0584639862f2102263c8c380a30f1a39c401b90bd1c611e36880818c806f098c21380a32102263c0b08c7300a6029c39f87411dbe1e7c3d687bd07c611242b0860b14d63a0c78780371bf2399c01783c9046a14cc4cc8f670b4518be84091871b6a05846398bd1179a031c0608e3101c233d40bb84272182399c3178519219a39fc73884cb02fe014c6b080a7005a1cfc76f879f0f7a0f248758449142a14cc741860b0f1a3a12317c16118e603840608cf5084e461c6da8177018e38c4840862f0f7a3b7c3da80a701560114029823d1ce23a1488084371cfe0f9c2628fdca103461c6da816118e603848c480c7018238c467a90812182399a840c42702c231cc1f88e7100b6440441e90cd1cfe3a1411e8617091242028c4c0e1230e36d40b08c7300622f348608e6707e239c402d9101104620f40478faf1cfe33d474282111ac238c40ac80cf047a450a410c8210f25461e0b39186905f20bc3de518782c22ef463950eb82c231cc535844921d639c41f88f291ccd43ae22590cd82c231cc28c91011cfd431621a841ca1730fc43ba50938182)))) (q (q (q (ReplayFast.packedGroup 6 0x439a873300ea1ea43e78dcf030a2f0423d8487234a3a923e7c17f1af61f3c82c804d1d49171e0bf8d7b0a3e2fe45fb85c721fe1cd403a87b31c2607e43e78dcf030a059c2028f1708de119c00e8ef68f9f04a40ac80cf00e603b41558459239203823d9d0fb0f4b088407045c7808a013438f8ea4888b32341118c5c88830e0c37640b7a38604d422085c7016e10942108e4500c2108c2898e52816f11046c285c7016e11143d283b70f661efc3e0879f0e6e1dd46f28de90c1e476c3ba8de90c1e28dc22c8167080a103c26890e71a6a13b400781291e2e36d47708de107fa18ac6f586db15811e9605b87a50892183c6f4877502fe1e9c6a88255025243fc6da80450a2639123d2c0b70f7e1f043cf87370eea103c69a81291b6a41646f04445888236142e384450f4a1ece78d84490c1e394a3d2cd850882171c05b8029088a00ec1db87bf0f7a1f0403a879f0e6e0f2429987a521ce2a642d6840f1a9a467c69147a58f7e1e7c51b84590f7a1ed40dd87cf1ca6391403084390a320ff41f3847b09fa36945e784051aa2126472d862b025218645044445a1f61114224860f045238ba222c17f0a3e02dc265843d007600a41db87bf0f8201d43cf8737146e0f2422c85330a7614d482c84e9080a139c0ab91ef233a35446a48b3f1686348c85d8bbe816f0edc631860f084a16b405b8c5f17de1ef48cf8c3317de1efc3cf8775217e311205bc60f084a16b426580b71d7e311205bc7750a7a1e943d088050f8208c42e8844518ae1ae428a80b68b8f39642208d85154a3dac8e985e30b8e1ecc3df879f0eea37843e7c0290f7e1e7c1e487c10e6e1ef43d4804d141e36d4038873b902e078c096873a8b8f178c2e391d30f671d2c78d851d1ca9171e8e98029076e1efc3de87c10f3e1cdc1e487b30c32171c72a8e47233e01346d390ff179e354a3d9d1d3170a1ef43d490fb0f6644cc1148e268f6700a43df879f079214d429d8a37076e1a14227908513a21f3c81084c3081e2cfc3d9508580521efc3cf83c90a661f0439b80751531405e2078d52970b2e147204aa59cb236142208aa51f32405a836c2330c01405e2f184f120da05fc80b506d8c32147422687bf170a1e7c3ba8de0a02f37ac7238d530a7a0134094911a954b3e6472c8d85088205fc55290170842391a552c4f10052178c30c851d089a46243df87c1170a116403a879f0e6e35241e485331549405e0bf8d531c8e132c28f90fb0252405c2248db50e6a1ccc3ac879f0f5228dc899845908f610142748bc102ae369c53581731451405e09487c10e6e36d47234e599ed611046c28c5b08423afc62287750f421f0472c91949f63120c3284f5d8d660ca275fd0fb0452315a72cc61918c936162208d8518c23afc72180611eba10e40308e57084a1efc3de879f0f6a28dc22c851307fa39441f3851908f613f46d18e57081e10146a784991cb218ac094861314113afe2208d851cae318475f80950c26396275fc04d0f821cdc87f8ebe9ebb3c6c2898e509d7f103c6a74d85888231846c28de718c23d742108ebf009a10842f180290f7e1ef43e0879f0f521cdc51b83c92266283c87f872b80e214fc22788170e561fe26c2cd851ebb3dac7214ef582b6052618d81489b0b10842f181bb1b0a3afe3a5851d1cb13616026842100521efc3de87c10f3e1ea439b8a370792283c8368070970b00a43df879f079228dc3e087370f7a1ea42108f3f1b6a44cc50781270fff203c79b881688a329dc3ee4441844611048f384510ffe018478d8a15043e387c38f8e188fff1ffc3d382551d7d1ffe2288b851e3628dc22c87ff0c3e47ca5c2cf1b02523bd439a879f146e11643ff861f23e2116410f91c91c311ffe78d8a150ffe112475591c91f61114601483b70f7e1f143e0879f0aaa1cdc51b83c90cc636142128617046e2fac2da85f10f161a8c2288ebf07b22e140008129043e103c6a04b858a421a0c0fc8a73170a405a75fcef502523afa77acdb5000207e47054d859b0a087c70f4d859b0a3dac3e087371d7f103c6a08ef51ae536163e08737025243fc6da8001008a07e48788e0a953304a400081f500762a640504441844611023ffc4210ffd2a96094800103ea132c28f84e91533055c8f54441a3d21102503c43907fa2fac2b083e8888343ec8f38a07142a3c6c7408ebf0732147c0bf8d850252057c54c8aa50e661ce43d48fb5035e069c2208173210a2f042438eb0954b04a487f8db5008a144c7584a99812a41647584a07940e187c30b8ec4940f479c01487bf0f3e0f242998a370cc611643e087370eb201d487d91f523ee47b41d0851d0c560ebc54e8a91095a12542578aa51532281c1818f5ca3ef43ec01d91f70d4e439c1108db0a3ef088473d51f5a1f600ec21e84cb0a3e05fc27384e902ae47bc8ce82211ab94676094919d00020a9c0fa81d8a3df007c0dc841d0d52170a8f4d1e723d247ba8f9cec102fe361a8f7d0fb23de187c8f8c22102c142168998db508f61ce45e08fb5210947be78d90fb012a11247d8806123de1c7e1de871ea3db103c6c351e9a1f647a411091eca3df3dac75551ed881e35728f4c0290f7e1e7c1e485330f821cdc03a812921fe36d4000804503ea47a40af91eba33a0a9c00851e9a1e239b28f3d1e7044647a285bc44f216e27428f4c21f18a1) (ReplayFast.packedGroup 6 0x178c85e860b0c26100c62a852f188600dc2e185e1013a176c8f98017001e004c2dd8b0f192e2c4c26945c38556170a215c05d247e02f42159195018644e485e8613244631522e1c849192610f4265831b083a3d744cd452f8eb21a9c6214189817a48fc02e8189018644e485e824f1e0e08c4633424fa1b231220c4c0c3227242f48c687bf0f3e1dd41148c46816b059c04f405da47e017405a90d9018644e469c82251aa902d605e923f00ba02d402680c3227200a40c487c10e6e14bc038862903ea0a3c14a8473049e42120c4c0bd005248fc02e80b5009a030c89c842b0bc6025422391ef1e36182c28a85c30e6a1eac03891a503ea11ec6c3809d051e004c12781890c96132c90d464b9ab6089469f45c38a2a00a406191390f3e28dc1e484590a66062429791a7013a176c00b800f002616ec5ac8b5b1b06134e26990748a5f35741128d40831310f46c140b58186027c8c687bd0f5235842b185ad0856183c3e285551cb21efc061913902ce02d47838d390462355205ac79f077200a43ba8a370792348459d853b2176408202ec0bd009a030c89c923f0856178c09490ff0e6a1ccc39c873700ea1e7c3d48fb50f8246948c68095088e47bc78d847b0c16145440583bb203a00f47c3815702ce27fc21e84cb00ba3e9c5e0850d223a05cc0c486ad0b86069c325864d0a5e0e4c06c8203016a0a4a405c04d0186202c04f4a0188b21012405c129004a030c89c815702ce2804600809d001a02e40b981a707260a541078c03099601747d3880b16f22d8c54c8bb2980700946ff8e61153236ea600c43d1d35280609480c32272446c51b853308b2280487489ff234e1b3c04e8c031802003c3d750e9899643a2500c43d23e627fe0128e191baa2a6473d49fd87de430205ec0bd247e48bc69e414b88b2420205ed23f017a42f49178c4c817b030c04f80c3247e44e407080bd044a2e0a05ec5e3247e030c89c80e123764904314815f0252052c21e80bd013a004c265841d0b7a1ba40b383b300ba42f49178b811b26385c101831b052a28b428f8a0113fe1bfc4fe414b82ce030c89c80e108560ee49178d9302963842920d23f245e384a91fc0c31e1d3f6e7ed83c6a42b035c90a523d882a147c2419116a4770fbc91cc2090aa618a48cd916f246f00442d486cf204548d67d5922288e701341f887bf0f7a1f043cf87a90e6e0f246b080710a6615840fa85a0879f11cc1e75223844a00da31ec1790d4e13149114403859219e485882c905820c1c2d0863d05aa15da1e7c403079d48ce28e8613089548c609482ab019e01cc0df8e70a45f030c89c92249ce339c45aa4009801208728ddc0c3227246ea0e0c52709a2059c0e047e78cea0b223afc6a709fa1d7c3f3522d8a3a112a915c2271bf92d56015815f055603aa5a9cb5516a60bb202ec43d00b948a62da8aa4a44f00d48eb5225844a0382911c7590fc213fa910c40d09fd1bbe10886eea43f16d4827521d902a024a080c1170201486e286841d0b7a1ba2864c6d51b091b3636690c89fb31a1c34586390c863f6290cc1c71ed9485e02390fea42b119c22b521389964012908c3c9078e14cc22c91aca41f108488f4f698bc21b3c146c5db20fa0ff42428f690f5d098614682d504c1483628e8d1ca4170a34130c2d304c126ae28e89aaa41305e465f52079f560c943f885bd0bb12cae5948b2b0ca1481620d84eca407109468b50018a664002900c37d052547fe28e8c9aa3fb12c44ec51fb886239ca3d7d1090f5d47e62998f50a30f461c1e451f7a32645e28fac6d50bbd47ce3149054a3e33b7c7e451ef8c26297289dc433098a060489d51ed8daa46b28f5c17d107541b62b0906ca3d3427c4c1883b1dc6079c40991e79e6e11f28edc3830c09474e02d8f22849b09348e94bbf854a2efa8ecc68b0d0e169a8ebc29f0546074a8e9c25105d946fe77185e5213d467608890b296870a7c5a151899fe644c60ce9178a1170e0c842c31107592cfe30c8b3ea0f3045c09c4c91a0f23aa41f98c90a0f30fc41fb8c8893cb0c044f24b6f96da2dbc176500b8ae643c421b8f791dee169c24285570d323f3c39480649fb71e8c3a880f29fb3157c2d24fc580b60faa7b4c01507cd17462d6860d0ba139ce0238e729def0ff48454ebfa2621122200c401201514a629486710b5114a62d485a70a52157a0a5c0cf0295396e2378f689cb31a0434185ec9b0b13440b484ea9aa70df41a987f081bf037c03744298852467a69ac5210cc6150c79d87f297df0f040dc8020979f146c1d081ac977f0a7c08345b38b66130c3c34b858ce2157a5a1c30505d92cfe28e844c954b10bc8cf4a5b8d32169a2d8c04d0b6128267e787288b6300a42d880708fff131481045b1a2660f8c6da81110ffd06162d88a5a826b0dfc12d40b7826a470c05b8185141246fc7254a9982b604a41558fc4941343ec07081850452392a3d9c1790f6505260ad8148888b3f647c44185888a06141118eb7237228242078d7a82933e243b187590291282601d812921f603841cc815f0f9e439c6e74805819641e23e7c1791fb61a9a3d9c15b034d171e1f3857d8afa0fb20c2c445030a08b40bf91d91a7a04a42e387a704aa43fc000804d03f2416470345c780520f1c22c91c923ad061622280290a3e05fc6bd81290b8e3aec3d98e1303f2)) (q (ReplayFast.packedGroup 6 0x8600c90d900760a8c1528021077a050c0338263053e076c0e9809d0b1e03242a98595124a02dc30e8bde8313019c1318061016e050c5e98bdf15e22d1c30e818882830fd40c4413f8c3a3cfa04ac3f521fd01be01e897480cf01bc0a0862f027e019c10c8b1f018e1934327863f0c9210ac5958b3108123ca4592855f07e214f44db4067827e2cc423c813f16620d7c58f8ad700ce0fbc1fb90c11649019e56b82dd05460b7c15280950f7e1f043cf87370eea2c941dd803d0042011403390ff07f63e7458b4095a31a3c6c04a8b35165e3e6459444798c322cda09fc13f05b60b7c5b98ba703162ce423c873310ee42f456e487796e6011c09490ff22c60fbc8608b6288f32dcc5d38b39084e3b7c3d4847902fa2d9c265887715ba011c054851f200a2d941fa8d61031228d42f2843b16d921de5b98b690c9218fc16d82d1018e44e45b08b710dae0eb435f839d136511e641d8ff316ca2b74215c031140504fe16d82df0276062c0bb82dd05a20a8409f8ba716a610ac58180c7131a0c6c89c8bc68857437c7dc83ef07ee11648408bde86bf00ec215413f82ee193431f82a1053e04fc89c817121f6103c81a835f0abe0a2c23c8159044e2cf223cca190b96286a09fc177054204fc06380311e1626347878a0306362ddc5dc8b45036600ac6ac413f8b5e05dc213889506362bac0238ff30e7e1d0439b813f08f205b45a2812921be458c1f790c1176511e6575804702ee0b4416f88770e4e2f0c0bf8b45027204a44e6413f8636056409f8b45204229141db8479176522562d78177054222541148aeb008e3fcc393873f17861d644bc8a1302b205fc5a2497982ae05b40a280cf168925d6151829f0ab6076a317c14100de42f44ba8ad1142e0b4416f82a1053e292406d8129027218bc86f815916b62c8c18d89d512f227bc04b82ab067e2c7c4fd828523ad18be85e8a17025200a45b98b1b008e2a3488d862f16d92926524840f16e62ce2524cadb05b60b7c09d818b081e00a415182a1053e2c5c213817721ba2d6c8b3873f168a07d43cf831b03a60f247b18a4895b700e401d8b3d16b608945a24a1795ae2d6c5758a17081e2b6c0168b5b15d6057c151829f007642240ed81670a662b741e48177019e0c6c89b879c95a325d485e83ef07ee18a45ad840f15a22bac50bc22515bd25d64ba83ef1e120fbc3148b5b081e2b445d9822516f125d685e8975164a2bc42138047142e3fcc3a08737081e43fc5a34a1785420a940b9817702fa2d8c50b8bda92eb42f416e82df007a0eec7d18067107f00f486d4219840e489a0a1c14315e20fd45e9414387ee3cba0a0c06f1612030c0a081431fcd05065b982db05be05040c79059018642f416882df05422bdc10c805d16ca3c2c09c8b4b025225e418d91391771086616e82db05a20b7c5b78fe315ee030c85e82d105be0a8409c8b57025225e418d913917910506061814117fe10f40a180b88283030c418842500ba2fb45b2843d01720114785883115ee42f416882df054204e44ba8b4b004a04a4067883f12f2050410c4b0980de0b6c16f84f116e6063c061854d10623c2c4ba817916da01745b2497590622bdc85e82d105be04e44ba812916412bde85e8b0900ba2bda590cb5700ba2d2a572c253087e16e4312860280ff3f4c3a5406f964201bc572803100fe0b6c16f80c116b24194293818e964301bc572803114062e6c5d38b4100fe2e9416d82df05422c840c9817d10761cfc3ac86a7236e2d7a501c2a3054a0ef4813406f974e2d0403f8ba51406145403783ef07ee43045c9406f98022e4c1dd8129004a0a8c152803d0042011403787350e661d6476f86a721422d7c0568b209803108c3a587bf0eb21a9c5af8b7382ce2dca5d3c471148b05b481e4a1789ae055203fc51f140501e603c807f1f45280e5018a45174a14640b88b7316be285c0ac8b4108e240f25b9c4d1232d285e5d282db05be2d7c0c78179142d2d6e0b886d52331291650184cb0c9a18fc0b8817f21f613ac8cb8fb716822dcc36a8b5f17262eb45d3855f02b2147429e8a449407280c28e8bac94072e2c16d82d107520a8414f8bad073a280c5384b5985ba0b6c15182a500aa00c4010841104b63f5a59dc2090aa6466c1ae8010962739a436785e0961f153c83a4ad18412154c91b919a956b0b5417083ac950f438c00049ff8ec206a24d2ca97192d202e8da84ea8fcf19e432840cb8196411a3d5c48524290ade15b85570021192e19781a680bb3f8c02e452f882613b204cc039013110ae10491d688071074367907c849f16f41954189809a025405ecced21fd017691f80bd018642f489c805d07e20fd412783f507e24364269405d818648fc85e805d0312307489c82251841062602e923f0312100c85e842b018644e429785c3a1b231ea297cf8709a70894633442b98923e1c62844038186027c016818900ba030c89c923f017a0f6485e826302ce10ac3df87590f3e45441e484590a66134c297864b0a3a1eac353840301a231bc63686290a3e2ad2201c167018644e485e84030c52324c2e187e719e91eae1128c348c97030c89c90bd0c96100c01b464b8c52326a201c2ab018644e42f18403134914be0b39139188e30c46288c55063618a42f0851d15a2138c54344d3805a1e7c1e4853322a21164061913907b2) (ReplayFast.packedGroup 6 0x11c6f8874a912b22545018c6e912b04a4268889519e2109c73989dd02e605f428a90050179225621c8977038120ae05e817f1aba20ac736910118de0fdc86f905919e120ae01783b707e220ac85e8c6e9057033c02690ff04ae1cd22d8ce2d07e2014c213882b1dbe1ef4224861f1d05019e71680e1016e33c421383f70b62019c22445b1808e109c4bf87bc823f1a9c28c8159025242ba05ec0bd023e470c677411f81c2047c21280bd006242f40508e2b0c2e059c6d781771e223b7c3de91930895047e07085b11cc2296c6778427112a38ac08f8e7d017a00c405081671b5e05dc86b8a3d1cd639ec1f8883b0c3a423252dd1c30179281e2038fac912b047c05e882f818e3c3a08fcdf31cfa047c52d45b19e5202f208fc0e1023e39ec05e821919de109c86b8e6b21721e843e088952329047e070811f19de109c8318e61017a435c73585b12326447a2d8c0bd217a20bc715411f817a00c45e28bc301820154832843f0716047a146c02703f201c205ecc6d140e39ac0268acd051a2a8c67780c31c5616c473d80e1178a2f0c86c8e61154237cc837840f1cfa356c05e8a1495ab15245874a07877a2a8c67784390b6239ec503841d097e038410a8e61076e2b3414680c31c563dac73e8425142a41cc3df4a078b6239ec0708aa319de0184566828d018638ac2dc8e7d084a285430b87c50aaa281a566c5b11cf631b407083f507ee39ac7308215807a0852551caa318da038421385b11cf62b3456a840f1ab604a486f8e731b5e05cc8544ad598da00942078d5a9547028c064828c8b630a3407085c521b239844bb8cef084e16c24bbc0c3016d16c62d882231c5516c65518df321b239840708c6d00520fdc4bb8e7d0c4e082456a87bf0f7a1f043cf87a90e6e0f1c1e485330b623bdc7354ad5a1b239840708c6d07ee47da551cc6d21b2398401480e107ee0a3411687751c561e743d387a101863b7c12a87c1154e33ba4bbc5c5051a25dc67780c3016e398455190331be52a8e4bb8cef0b8a0a3406180b71cc238ac070860f18da07e40138f3f107e39aa4bbc97714b74364730497798da011c070860f07ee090c3dd43cf889233b4847428d98da296c7158aa317862f141e78e61005203843148acd051a39f482191130a660f243ce87a71dbe1ea412a89771cd601342108d6100e215840fa8ae5051e40ac67749778b7218a480184370ae609443a385fe851b2f0c5e283cf1cc200a43148acd15aa2b6c3df87c10f3e1cdc1e383c908b214cc8f985e115ba37cc104805d12ee0a347354add8a6617845e28bc3038a0724038804d1cd60ff41468675133d2b6e0708ad7a3de00da56ac0e1084a2b3467780471e1e37cc56887411f952b4601487370f42412c8a24acd81c22f145e183f7079e3982555c3fd01a12a9e02380a72262423a551ce7b1e1e089c6f94aa181c200a40fc80671e7d296e787821f1be504fe0fc813e93b710841fa89da907b17fc39486ae84f70e8401b424d907a15cc807806304f6296c1264a9f88663c42531cff10e8529261f981292012423a06ac06301aa0f9c0908f16948b3e0c4c141819b3638dc0c08cda946317e482d427d84fa3f7a511ca17159e286e50b8a1a9433288c5678a171431288e37c87010de62aaa50dc70d15a9285e38986fd142d286637c86f1154d285e3848ad294271bc437d8aa09407031c51049fb82ce40d24f8c39d035d27be33187bd0f6a1efc3ac84c509fa1a9c8cf81792129037e01280de93ab135c1de90c48c973b6410e40eb8c9603aa4e7c0ab0c9f3b6c0a2446ba10211ac32749cd8c2e109422549b782ca42224d9c1771075265e0878a7713e1265615890ef03f90ad617a80e7056925e63418521221d0ce619c897914460cc45124979867e0cd4518497592ea25e454f8701159925e637f8717155925d638987110df22a8a08cc117023202e244ac619006d21de1d7851d2361193e1dd83948c9b185c77c8dad08990e2e05d838b017118fe0108bd6824b04946b0462f870611e61be86b688e7087c5bc442b8aa610aa1d4c209075110ae151829f012d0ea62a98010812f3c3c844809703b50c761fe85730b4d0b7e1fb8a151b5a406a152c2a3054a0ef478942dd8b720e5210cd0bd016d08562a8906083133f440d541438bfa169a03cc02908e5019e30f80368043050c5ad814300ce098c16e82db21b2008416f91c304b20b441d4818900f208d41108b2280f310ac10a8b7d16ee0fc41cc88cb14c601e44cb421580620a8c14f855303b506261108bb28287019c86c802105be470c215814316f22df45c38b1f02c30fc40298188828700c4151829f06390086033802104320584033802121b2087c5bc83f716b6050c5c38b1f22be062630e82350f7505860338021031211e413182db05a20ea416e82150c5e2ddc0fc899507420582317c0670732019c010818908f2098c16d82d107520b7410a82a1134e265418d81f916e62d7223ccadf04562baa0c4c0670042062416f822122d22dda16fc21f00cd062603382630192050c0108039012e062410cc21f15bd06260338021031207e45ad822116ed0626033802105be0b4409c82dd04c6085410f8b3d0252273c5b9815916b9050e03382630042436405b8bdf045a2de2010d0d900ce098c151829f007600847d18f0f0192076c2a9840f0311))) (q (q (ReplayFast.packedGroup 6 0x29ac54b87c50f7a15543da90d71c5e16b436d85010bda11ec2b08fc48fc31d9c7138c5701c203244bb840388720ef401483f7076e2e3c5c68b8b171204dc05e8f1b1ea21efc3cf8a3708b21f846cc84d102ce136420184ec93df1efc3cf8ef1079127b621284210846109c7178e27017a33641de82dd016d267e86d8e268b633ca471284530b62267a4edd1011c4d276650083c68b63014c57b80bd081227642d88e2e93b3147c16e9193123d114e22989a19c4e0fc41bd445393b6315c88090d7134202f44ec845293b7276c09b80bc93b7011c1fb8af693b338bc5c68b890062013c8738d98809f109c1db863d0db6013a4d0d1010a3202f24cfcaa11c4d20e67948c568fc3108c28c89ef1e351e260be91fa8b630fc487a8edf0b611d9e62b87671a8a0384014842107e60ee45c68b890f12474405e8d990a323d4478d87bf13de27da3b3c0e1005201343b3478981c200a4026817f1a8a1d9e094919313b51b1e3948746823316e40b384d10c4a3e7c84885dc811f05f454f405f887e015402f808d011e0e2c08c876688871ab43734137886a147c265813687d310fc77e424b95de2bac061844300ce02740068013007a11d46338c71076e16d407086c707d212fc3c4805d18d210e4418911115160e2c20e824b226a083c3148295062216a42a7848520f91e26061826301a20384363809d007a319c00684750072308421c8c710b6a0edc0e08c35209e144c05e478781863c1a221d23f044e311a1f4c0e107d2110c63446e1844e019a221c0c3013a003423a805d18e10fa63c3879d0f161f8406180610872444423a823318e23c1c633923f188e089c03386e107de143c1f480bd0ac23fb422187888dc300bc5778aeb078e0f2422c85330c523da2363c425084231c44c08c688d5f147c2658487097240144f6819180c6064208ecf35071e06340c986af023a054a350cded0636363a2f4c63b0c8a157a2e9c1170a5714240c743b387660e14900452582d64292274c83b1b5a483a26bc6c90ba61b3c29542a581820a92075c0eb202d0dee0298af6828f135c80240eb81d6436471e412b809a276a084c41b147103ae72780eb18ca042467383f70256369c0a3915108b2101428a851f12fe05f472a414781d631940848ce7008e0fdc3d3825521fd04ae0758c6507ee042486f8ce6821303ac632802d076e2eb45d881291c9e02dc1fb812b1b4e0564067811f1caa132c28f843d021205c401b81371c8e01346da911b0e6a14cc91880750e4237ac71881b100763f1a09bc3bd210e121c20e85bd222d04ae1fb8bad1762059c8448deb021239547a88f1b0f821cdc4d04109887a3f02075c0db1c9e00c40848171006e03ac67391e301820a946f58e4705560fc42048fd51e06267a075c10902e200dc87e8da7019e0564727802d076e2ebc5d58177009e395409b91011c8e35644d9873f0e821d0c03a87590f3e1eb47da8147028a45441e489830992131c075845d0a4a04447764109a1fa369c727802d076e2ebc5d581090182339c0278e55099604dc28f910109d2391c22c8a0d1365013e0bb8427019e056428c86a71dae413c31e91430eba1d84350837b0bd21d0c0d486e1214204ac027883881cb1b1c07289f28d8f27640738a26826f0fc4363409388de33d202cc093011e016409b46c7a202391a361c1e104ca3c82183c30722d918b6361862d0d8d2b3e185917c942f28645678a1715512c0e02990a11dbe1ef41f78f1a95ef3c6c6d690a095e303247874ae5a1422b7e6d68a9695bb03040844adb804e07e4779411f82f2047a50cc6d91431284e37e8a12854b0a948814429877210a23abc0250ead208e152882295af034c80842b58cce0ad23d5c4cd24290ade10582b689b313643d540ad801a02b2555c02117ed2a6e2178dda940710bc54d4073804a01ca15dd1dd0575225620d90f880cf019c07047ef9dbe26ca033c06721b2398a3e1c047048645822d8c7bd15ad046e76f87a923d1019e3e18db10b6231bc033811b105633c44bb88950fde280c7408253087e44447368421223e1ef43d48d610c4e15848c54a038fde16c463787c31b62046c1fb83b7084a16d422387bd154a147c05e47ef8b6231bc3e18db1023620ac67889770fde3c2c6ae489590621534736805d1d0120ae0bb897e8fdf046c3e18db10b6231bc033826307ee437c6788977155626d208dc7c31b6216c4637806707ee146405e817f105635746fa90df02363c3a3e1c5b118de019c1fb80290f86145428c80bd02fe10146ae8459025222541e38e6d0f4e09546da47c382ce16c4637806707ee1f0c0618cf1140645e23e1c5b118de0fdc3e191791e3633c43f780bc8f8716c4637806707ee00a43e087370f86357487f8895009a39b2501c7c10e6e1ef476f85b118de0fdc023897f214243fc0b980bd1f5235722d8cadb1cda280c56e8db10b6220ac4178df495bb2b6c7368a21018e16c256dca031543440405e4a03843233c45508e2d14062b363de8edf084e2a8e0be8fa09543280c3df8759018e3c2c5108d5d0d4e36c2501cf1b043233c421383f11cda435c8808e81017a05f4501873f212d280e1f88e6d154238b410891d31aba440405e87590d4e280c6d84aa187e239b488080bd21ae3a0410c8cf114b7109c30b817d152e36b478845b1843216c4678497f884e) (ReplayFast.packedGroup 6 0x26825b1c02f1d7d2d8632d80e31ee6426a5afc36f03c20be48564b5d8b72188c2ff44b7897a12dc34b8fb08133030404c4b59a03608f421990e096af1cf48a24b5385ea414a5a5c6131b952d1e59c83e88d5f143c3574b45899e1aa427646d38c2603aa233d0c70da6119c3664b438d1a1a2c1f24b4185ae0b4c0c94b3d81d20aca2eac5d5083915c636a8570967313342098ad4966f007c00981d6966b10642ee4b3188321b2c2ee4b2f8832176a595c01322d12ca625689068da3106431485dc8d971b2c3688502964b19d41624b2382e247b2590c51b22752c7e0f385eb10252c6e0f0826b03f5144e36d8f1f0be610342b084fb08f63f1225ac6af225e144a15dc0e1163e332415d80c71636311a15dcb1f19923c2c69b84b51b1a28840b38527188e4074007802302520aec6f644b59e1634dc25a90bd188d12d658f8cc9026612d46f64b1f81c242f412580c3163e363405681c108ea10e46fb805d1bdd2c7e0618f0b1a6e047c05e809d001a11d46fb805d0a2637ba58dcb1b1bda103c69b8129004a12d46c6816721ce003c07082bb9e2e05cc15d44b5896a437a58dc40f1a6e00f43c390e7199204cc6c6410988761e740848b02962f08b40464b0f8afa1782568c24315a109b6023842700520fdc13649bd9f1a26f2584c22100cd2c0e1f8879d0f4228d4575c7c10a2a483a568c3f7008e2b443a0916087170e2c0c74aaf8052407c8a241e9887a07a2550ca1523ca358254fc60b089929ae1be8353075905461d6910d06fa054251cc659089e1f921a1c66106860ac201fc30b0cde00fc8584a27828e06ec79e4a238cde408a507c66f06160b1a506c0f706ae19bc86747558fda1dfa097c111089e039c23f8755025d28062218f5f0bb927fe844855b20be11a427285de8803084420049f782e2463a3cdc3f3141d0d7e1af802115560fec14f83a917022d6c912435f80421e6c1af83fa93e71b6c31e4133a1be04cc7dc49ed801a43c24edc3c90a66076a151ca1914462aba04bc9db07f6087c0108b8105460a7c4f6858f012d27b6151829f0076074a4edc62900422aac1af879b844e2e022a5c43900c22a2c2c183ec8a170fdc7ac43fb80422e821e9c50b071e04843758647091d0f463cd800d07f63de42e083d107a611542a549a186f2043c799499f87ee072a41cc047223520864108692879b3c641e6482386ae028231ac6b70a0516c6314855e83a3154c3154085877617742af407b80f60214184840f1e6207448b44571a40a2142254c81d07490ffe1bf827f07610f3e1bf828107610e961808692857b186457240d9806a036215dc42707ee39ca15cd1b91c95080640f869283d7209440f87ed1eae151431a845e8397109c1e7414b816e38e203dc08501ea01ea07ec35709d903d6018916880f702141ac835700f612949028823069e0c2414f8139095e03d415c82bd0962126407e814b07620b941c181cb0b5216942b6862a83973ffc1ff414b853e0c24042807b06b20d5c25284af027203d415c80410962126428f834f01fa0af49028823074a16a42d28fd91cbe2d0c0a58571082e0ffa07ecf65074a0a1c0f5859e80f702141ab8359061213bc07e807b0271036610081b680f702141ab835909de3f7401a80fd08ce12ac25482bb082e134426780d900f6072a15dc08506ae0d6427541cb8b620aea03dc03500f6072a411c08506ae0d648c291ed094a13aa40ac52502710dd620c85de827b0dd409e47e18822401a3b3cf470d870c040f081fc8c23173c040452d86021b0a161c265051d07c60708c6707ea3972042c085075d07be4bb80c881f714b41fe8576810b03ec0f780f703e220540428f0e83e30c240f840fba112205407d80a0836f06dc0eb428f83c227920f7c309051e07bc1618f97051640ea2f2c6870b631a2c2d242bf8aee1692147c67903de0a1c1458309081e20547dd8bd1027107be0f7840f102907be2d886790cde0afc0f780890b5107be10485a703de0a3a2d8c30908af103c16244038aa616a21ffc4570d6e19420f7c37f0d1607bc5a141f181ee04e20a5c1ed03e2052a189c3131c76183c71a43138c3a184474942e78bca47920a5c0fb1f7d051e189808901060b9a099c3ef029502360468e27028e3894070876707e204cc66c805315ee16c405e41338266051c712808d1c4e1d9c5108d9900623c2c6a280e108420ffc1dc8b8f171607a402f843d1c5e487c05e43ff828e38940468e2708121d9a0a3c08d1e520344860408d8fc2051c62b83ff0119051e070814719b2100c05b4147826603841fb8f0b1a8a04a401489ed1ce6277486f817302fa14546cc81470179023609980e100b644047c080bd1a8a14640188a21104602346cc8cd9024605640bb8ed713fd114e2fc825a880f170420e413388a6389401e899f08a6389486083d901a204cc05e80e101822c0c66c413388a638944d08e2713fa276c2038e2f107204cc6a2440788a638944d08b8f171611ac20380d09073114c71280e11072013487f87370aa21f048c6806693b7114c8188e249343114c3f0c83f1c49114e07087e10182336422989db0b6327b41f8851f0b6205fc0338d45005a2684535919493431efc3de879f1dbe0f1c4d98459080a3662229c7e10182336407080bd13421f840608cd9017a05f4070851913da0ffc2298067006e)) (q (ReplayFast.packedGroup 6 0x1bcc4608f9111892eb65d88bad11852ec645f830d12252ebe384870f129d1f86438870910c90d1645e83bb003210441bf8383070222ac46287e1017e17ac1a24bad8e0a23025d5c2d51e192e9e46186f711892e963448ba18d4a140a1a1c2f10685182620c841104f20c341e786089737249c49486f112552e3e0a688ca96072c0c4614b8d8b26074a5c5c8d711b21c1446d4ac5958a258a581c8b10e122302562c9610e122442561c907124e1c2449446d1883218a442886d0957f294c4b589670dfa244a368c6290aba10641dd84110da20b6417286870d122f648a38be50c2625ac4b386fd075a244a55ec8bf038e23b2537c41914dd1b461dd84110c7e0f0420c86d09567105c25584b109cd18be20c8417062218bc1d64a27944e25a44b3870912252a5654a894f12a21c144a64ab1911a2224382888a952b2a544b4871112d92a56385870712cd2a16529896b0dfa259a53dc8e70e0623ca537c3c1082241a2529ca530e021c4c4b74a6794ce1c04386897094cf25ac37b896894bf01ac4374a5392321be448a4a4380d621ca513ca27122e1c1448a4a278e261c344b64a0b8e26253a3f7c8570e0a2162368d0690da11a5618681a28c5b3b7c3d491be8abb004c8b480370aba18b41148ebc8c5b1a54314855d17f62ff420c83c10822176c31685dc8d2b1a5407547dfa19624222aec3bb00260ef434a80eb013a42f4061855d1d1a31fc68083f5081e35b486f90e71b81157634a80eb0026027406190bd077a32443ef8d0b183600a4026855d0f4e095487f840f19651f7e34a80eb217a0ef464884270fbe3224014855d0f3a1e9c3d08edf04aa1f047f9908f033a1d2a3efc69501d642f43ef855d005200b42078c2e8fbf0ef4648805315ee105c208879d0f4e1e845818edf04aa1f0464b883b241e06746da455d8d2a03ac2ae90bd077a324420c8e7f0791157634a80eb07760ef43ef8a0b1e1e4224063855d1d1a31fc68083f502ce05b46e090df1ad9157634a80eb14163c3c06390890fbe007c00983bd02ce05b43f78d0b183632cc02681290aba446a3f7c3bd1922007c00987ef1912310c61789b3005a1cfc3cf855d07911fbe1de8c91003e004c2ae802910720f24094879d1a661fbc6bb4a0b802645a44ddc03712e708941148e20906f0cc419d891690130cc419a88e08ff30cd41a589028fbf004c3ccc0c301391e0611780368eab1064208868b05ca0ba43448fa48d83004c04e4695965618ca348c013014118ce11080368c5b153c7fc44ef845600da26dc21f01d5127e00f8013209111f630b919488a326843b581fa867b220447a833d122d101e21e84d5080d0e8e16b8f8a86df14645378355979a1ef21a9c24322a90d1e71d8345846a33fa173c4db09c64242159c83722190abe3528ffa8523039c5b74279861a0a1c79c414d91b61c2446c4147822e0e3c284818f1e6a0a42098c6590d2503a60748a0b0622051c09885990b26161c5608abd157e068c5339181029a1fe4562877d06b20d4c53d8a8505ea460a0d1c37f04f20ec20a6c65d0b96079c17381c9029904c64dd80e91416297c17f83110262051c1ff8a6703462b140c5814d829a29ea0c5c6610386062c15841a385fe0d6c1ac8a4314f6038c0e182af031743bc5c4414d842e0d3c542414797160eb2098c32d01d2282c188910d075a294c1be8195033a2a145218abb0676062a074c4b101d229ec506807b095604c47a984ee81d305340a38a5f05e603a418884ab075a127c558832d1566199c159819f9e761e020a6c14714be0bcc2588abb06fe0e041be8a6714a62a140f084ab093e067c5588ab308fa1a1422841478b322b042588abb062212ac2c98587093e2ac455e8abf1566051c5c683b0828f0dfc1c08a6714a6479c8c040e98956036c2588abb156203a4521814706b6127c4b98985145a0ebc5598a5306fe0df41088685033e11f45338a8514be1f740f082f314ed051e06d8311158a051c1798a5f13760a147c58088828f036c0d18abd068a26ec0dd8347028e05321a3c28502990d162c58ac109622aec3858ab10cce0d2c2e683448347068c55843458c5a453c15841a38cce068c52f834b0b32161c5608abf0b92072415887551d9d068e33380db038e0d1403481a303c62afc1a5858105622b043bf872f0b921fb441985430c661b121a2c6670622127c09c84b11566045c55d8a2d14a60cb423e82b10e5e1f720d1c1c7069626520cfc10f0226282c24f8ab28317138c56240af833e2b0c0578a7b031620a43cc881f0fbe2a5455d871505fa0d141a38ac50caa00dc0d18a4306aa2a141b6869f0746088c36043479b56068c5214345868e0d145628dab1485067e55d8a95034a282a0c5ca9515761c5434a40af95862aec54a87150d222b0c54a8abb034a282c19f865b05fa207c3be82b10566036c0578a43032e294c4dd811701120532057c8290f322b0c0d28a0b067e1c5417e818b06de067c1d1880914ce294c1b58a85022e02ba0c5cac305fa196c19f881f0efa0acc06d82b1034a282c38a82631376289c0a6c1c314bd02be0a6818b015e26ea1b7c36f07452e3614289ba97170dfc1be8a67042e2a125c4c26522ed2e1e26584ea96fb1a1416787db09012dc60358b6896df0bd48ba4b6d9dd245d25b4c665038e26525b3c77d103e426a5b2c68303ce) (q (ReplayFast.packedGroup 6 0x15745978a6f166a104420c869117222e2c302821707060eb41a889010e0a240a5c8c27f0fdd2cd63488157150a0e4c005855d07760c445978b351d2214745c8823304a2094c1d68cfd02d202946de4b91862229bc20c8013082218141c1916907592cd62ae8619150a0eec00f80130d820a140e9922a965f2cbc30c860d1d252cbe74886131d392cae25184ec950b2cac1d74a6f80261b041459169075d297e4788f4112d9294e45c88d111ce062c4a848df8a3e063a457c3c1077e1b32368c5091e6917de1a880a080172cac005449f893e17dc4a986f112a117de37d870712e1127e4b6896f0dea253a12fc2211bd9002e005825f03ea1b441dd849f04422f222a7c3c1077a17dc76843b5822a16444328479012201ac63a400b80160dd41dd86d1172e2e4c537439783860714474400b87761b445cb8b930aa6377c00586cb044a3892005c3bb0da22e4c5cb83bf1eee0ef4719800b04be15741cb83b5122e11e42c585791c6a245456283f50caa078c7a44479922e157451389130af61c2c48883df921a0f6c24b890a876b1b4412f81f507760fbc1de8e330832105c00980191c6a0fd462c8091061e3bbc79c8478872f0eec36885531bbe153c005825f0aba0f041df8115072e24a459a858b17363c9c0e188f711c60cec18282c70a4a38921cbc4190b1a177208ac907022a16445134345822a289c2c88924822b16342c58ac280170d141ba855d07761b444578397073a38945ca8b9717220ef47198b93068a097c17c839303ea0ed400983bf0032154c7bb8ddf11be16342c585791c6a2b0c56283f503c60f6c1ef8c5903fe17ec0488f230ed60c840918d471e66366c067802b02ea06cc08a800a91bf1b441dd88af068a0e4c12f81f50aba004c00c8a270b22237c0488c5914861c3452f89249487290c49448df8aba0d141c98ab3144d22be138825e8bf7153c2a9801300321634048836106ca0c2407b82c68a8315044b8870312a1150638786f712a5135e387871512d911ce5d7896d0e2a25421a2c6d10aba0eec1a284730d960e845c9447387422e5a1a2c6d10aba0eec1a28bb90da2157420c83c1077610441cd8bc484df007c009855303b1097e1dd826f04be18fc150434597260e6c5d942cb865e039c6aa425f84de097c20c834505963bfc2ed43d5894224d2165c345059609bc12f85c50aba105c1e08411077a2cbc04b86231da20f5446089610b36249c26b83bb077a1a345ea83db12850f5617e86fd12ba259432b852107aa15021a2c2cb04de0d142ae85d7150a09bc1dd83bf0d121a9431f8f76859709bc12f83450da2157420c83bb077e22c42fd82cb0d123bfc35285db0aa611cc7bb42cb922a1714529891912261bec2eb859b0b0a243448789071222195c29085410fd61ee43fb881f059515fe18190ea8597195c34982cb060615a443283db0932242a137c8af04dd0d1e4b786f712d909be12f83450b8a15741e083bd1162230c5818ba70e1a1c3c2fe88bf117222f431185970b1645ac8ae88b31176224427885050cba148445b854107b6044c3f58f1d0901097e1a286d10aba0eec00c841104be22c4455826f11862e9c386870f117e22e4311916b068d09be2ae86d1068a097c458857f0d0e22ac1dd866911be22fc380826f118a2e4c5d048df8aba1b441a2825f116215fc34383bb003e004c04b85d7224e1b2c01f8bc9067e22b22bfc8ab11620eec00c84111606230438a86fd0e2622e446288bf1dc2188c1a3c0bf060d0a863438a6e84bf0d142ae82a10afe232c12f8347171d097e2ae88df11ba1a2420c84110d960b6c04b825f11ae180c389858711b1237e38086fd11ae166446c457f85420d14368855d08320eec208857f179a237c34385990d9618145c9823717c5237e1dd8a5311be244c48c80970c46161436589110bd62f925e6c3bb0d1218fc36548df8776294c5e686fd11be259a5e6c3bb12d6237e04b86cb04ce2e5a2bfc3450da215741dd8019082215fc1a38307017e179c3f8896d0e2a1bf44a8916b12e11fc62ae8baf0e121bdc8b5896e8bcf157448b89150de21c1c48c916b12190a8615088ae868f10642cc85930bb10c1e1a38243046e336a150c55d0da20d142f383bb0032104418382a11eea1fc435582e5070e140c05f866914a6237c1ce8913119624643118585068e17ac48848df87762f22183c5e70da20d1418383bb1792202447a833f11bd2f26712821f1bd92f1e17290688bcf082c2a9801f0026179c0ed867508ad2f165cb906897870e745dcc3a11c49179e2a98374868b0d142f388ae8aff106420886230c0615fc2ec48af883217742c783748bcf0d1418686d10026179c1d586e986b60282239c473172517ee20c8ee68bcf1b4417282db115d0d1636883c10776007c00983bd0dd22ee42f380970c46175c45d81d7213222b40e48ddf16f61b2c1d582e10aee0d122f3cbc3118a2ee436883bb0032104445f8bc506fe0e042fd88ab017e179c1a34bc58da20ec25e1cbb90dd21b441dd80130d120e0c1d586cb1726475c2394bb98dd21b4416c82d1115f1b2c1d746e98da215741e083bd11862ee43118bc311821bc438388c511720e0c374916b0d62224445782991e720b54177830f060a15dc42f88ad117a426c40e8b6504b622aa5e1c55d0da22ee420c858b0bbd2ee646188bf0e0a) (ReplayFast.packedGroup 6 0xf041dd83bf0d9a140c15786ab14f6071c6f6832f11f61c0c482439b87be0ed4005855d0776118447882f10cca117c46181c71c0214dc2c0896303c614842a287f50e5e1dc4158839b03f514de2e5896888bf19941da82f1059615741e083bf0a6e138449c859914ce125c4a2844f08be1f44397869715663c9c4398903065e3dfa29bc55d10f22542230c3df076a0b2c2ae84610a6e002c1dd80810b9e0f7a29bc65d0e1e1c34476894d092e071c2708941068624d42278f7088c30f7c32e83b50aba1c3c38682cb08c223b44a6849709c2250449a844f08be1f44397909d096221ba230c3df0cba0ed42ae870f0596002c1dd80810d76166445688b9052e138424b88b5116e1a14227845f0f921f44408872f0a6e0d0a1efc3b5059605ac005855d0776004c00e83bd08c20f7c2e4882312b623a445d870d0e1e255c4a4858509c212b424b8955096224c4490893f10da041c43e45c9944e2c0c2c7895b0e122562230c3c10776138c2308b850a8f252438a895888c30f041df86871046252438b870312ae21744ae43df876a0b2c2ae83df12b623a4384870f0cc225644a484e1092e24c449f844f08be1f441cb872f06850f7e1da82f902d6002c2ae83bb0bd2208c513808107be25b41a388ef0d7e28c40c5814c87bf15741da87091e9a23c21dac16b001615741e083bb076a0f7c2af88230ce219e448a8917144e2384040858f0d7e3d0445843df876a0b2c0b5855d07820efc48783df012e118448b84e309ca243448486630b9222c42cc89150df6246434486cd0a8e238484d81c903d517260b5890f08c2245c00583bb07be020404b83b505960f041df85c90fda1b341cb8b7a8b9305ac1658461122e1394484866309c624341da854711c2071c2e486bd122917261dd83b502d6118448b82cb09c624342a388e1038e37b400586690dae1aac40488f48a8f05ac005855d0cea42c436b89150d4a1bec48c446180160eec30883df876a0b2c0b5800b0aba0eec1de891308c2245c51385c91d1238041ef81c511610f7e0b583df0ab91186271890d0dfe1c4448c891502e20aba1dac2cb003e004c1da84610efe151c1ae81da8eff0b2c1da8461065a05ac487800b077602043f688e10cca1dfc54289148fdb0d742e7891688c305ac1da890f00160eec23089170c22151a3bfc90f0376007c00988e103b243342c2877f12221fb4396c5210a89151e0b583b5121e245c32e81bb059615744898a270e161724486849709c2242c484844f0a8e1cb43f94461876a0b2c0b5800b0aba138c272890d1212118448986ff0e22246415789148d7b07ac84d446182d6243c33181bb0016157423089150df624640f586a521361b5c33a88e088c3243c33181bb003e004c2cc858103b22444511852101b6151485a8460876b0b2c0b5800b0aba2e441da84e30ce21b5c48686a512321bfc37d89130b1624521dac16b0aba0eec0098019077a1af4513859315660ed445846bd82d6245c005855d07820eec1df83bd01021afc35e8e5d176a155c08a858f0b1615e4458891512221bc4383830103c60f6c48c890d12163c9c1e98499166a23d25c8c17105950f7e2cc85870b3a244c48889070e160f7a59ac899132e2192542c01f0026162c2cc81d6906f0f6c24b893e89af15744b686fd12e2002c1dd816b144e02040e9827d029a099c1048229042e389448181651da509f61c685f904f9074e0dd855d12da1bf44b8868905fa19fc0b58a27012e135c4a883c1003e004c1df88c303ae074c13886790a063c9c2bc869b12062b1414c836d106e078c0fd876b0f223ccc7c78217171e05d42fc916b114d29be1e083bb03860714478895b0cf2157a446c2271bbd21fe00580130bf20274141862a8177006420880b9017617e48b5487d81ce0f6c6b1482387820eec41148798e2e16644b448238cd6157a193c3c10776157c2c99164859705ac440855d082e0f041dd83bf0032104400e88230596222c38a86fd0e26221444788890d123bfc77086a5012e02fc0a788790d9a140c193867510fe21f41978da902ee33a2165c16b1102208c005855d07820efc34382cb110a1c5c3818889111e217604b86cd055d0b2e0b58881104619a434383c10776004c1df801d09be12c4081888310ba18fc366850314461aac43e82cb10fd208e2ae841709d6223427687090946222a3a3c96712d61bc44b442b38df6259a107c4a3020505ae5378a85041e0acc0b58529850a1b020b5c3bb00260ef445f8529172223b40e180a102d637ec36080c71bfa31240a08d388a530d5c34842b3841e2a14537800b00260acc46b809d050a22fc2948305075a0df410b88fe8a530eec5c888ed03863804288c2291bd90ace537820f150a09fc42a420f904629bc005855d08320f041dd83bf082218fc59791471726083c18886cd0759083e4118a6f0aba002c1dd8b2f082210648a3863f07820efc3668a8514de157400583bb165e2e4c1d6820f10462cd41318419002610441de8b910a521a44271809d0186031c873827f0566034430287470a2208a403e4b3586b23c02411ca6f001615741dd8013166a0c145978b9310460eb259aca850aba0eec59a8619044e37f45c8c20922c92cd60058a8517222cd25c9c41908220dfc8ed4b918776007c009820f074e074c03382251c012cd600583bb150a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac5b488e701ff0c2c07f8a85058d036e07c81a10112002c251814701b612b42a78249092e0e342fc8a3122d61bb434d86b109e212c42cc819b01760dc413388b5126621a449681d511f1099e1e288bb12aa21b449f88fd03ab0be40f1811107b60a645be419b9166246c4908867123a23dc49182f903c6197c0888685089e0a641b681d481b7051c2ae870d001607ac06d41478aba1c341c983c1077e164c335857b0962162c5338935117e21bc4af84971e4e0be434181e3128223fc227811105320db416787db08fe0f6c1a240f9834202242ae870d001603e40cd84a304ce051c53384ad0b1609220a3c55d0e1a002c20c8411092e1b448b583b50d3612c425681470af6162c30141478bc6051c49288b31236248448e88f70bea197c227829904fb25e4491414783d617d413e83c511a622ec4aa886d127e051c47e427d919e22d44998869125a23e40a3c26b0d0601ac088814684cf12b42cc834312490926495895d078a24ea0cdc55d0e1e0ef42a081db11a20f4c49e85990aba076c45c82f903c209ac2c0858b0b2e252c4a4891f06ba0f6c255856910d620043b8917a81f30684044855d0e1e03e40ed88d1113e166445c826b0aba076c2a083c1077e16042cb894b123e1a0c1ae84ab0cda21ac793810f00d623ec0a3c29916bd03e60d0808901f216640d08089094603e42c584ad001616040a3893111a6228449088bb12aa125c13382f903c224fc089844f07b611fc25887d910da1dbc8bd41478cba173c0a383c50335051e45988cd028e248a0cdc8cf116a24cc0a3c26705f207840e2910481f302242ae870d114612c40cd886e81b712b449240bb91420f1444d40898aba1c244458089120205341c486b11eea059419540898aba0e4c384833301121f842ae80db063202ec2ae814d07260e34513800b083209f4581827110ae0a0c12e89e104b602dc04682d50bbe17ec40a40bb872602ea06dc14d0726289c2fc80bb842e2e3a044c55d0e1202240cd88a4811315740a684730726289c38483bd071e1fc4368850907a6397c2f185f91202250c5628ac9171e298414c869f0666079c06d808910e20bec08882cf0f1e1f6c05d84e1126d02ee08887090e1a0e4c32f844f0c6e11fc29083db068a2562044c55d0726289c239814d0a120e3c72f8ac503ce0f7c08b813b03263e3c05180bb0f2a02243bc8b0304d6092206dc1e7071e14242ae87090da2240419982990fe217e453083bd07a6397c564894301f2051c2ae8709126e197c06d81e7053221c417d81111ef61c9207cc0db01f203fc43889f911de04445b643df871e174a1dac38f1da90d8620b84ec86bb002c2ae81db125e162c1a3c3c512910d0e00585930b3207ae4ab83c5126906860ab81eb0aba1c240ab855d08e6105c27684a5034221c2178c5411232245c37a890c85970e6c48c86ff1225083e009801d0962083a0f5c417165613aa0edc1db12d21c5c4a841db8e1a1c3c4a641d388c23fd20e7c41709da0654252886482eb19ec276416b882e00740a986d1029d05361a387090dfa25c2005c00b02ae1a42005c16b0aba0f0400f8013077e0b2c1da814d05e2002c0ba84e308c21a2435281cf129e17fc04b86cd1e86076a0e7c55d02d60b2c1da814d05e2002c0ba84e308c21a9434484e503760f041df82fd0e2a1c4c4a6892f012e19643668f430a8e07ac3494175837611cc2709165144e163c2c28ac502ea1fd43dc872f103e073c477834312d9073e384909b11e105d60ba87091272256c29086590a8905d64ac896d0cba1cb2005c00b029a007c00981750cf2075a005c00b07761574178816b05960ed41ae8a27010205340e784d70e12173c4ac417580160eec2ae82f102d60b2c1da835d144e02040a681bb07820efc58182f9166e15e40e98ac50e121afc35d868303c60d1c7938271120207ec14c836d0ed61e4479982171f1e2e3c0ba85f90fe22292178c14d003e004c178912717220ed4165800b0aba0d8427182af0737172438b870112a50d860a6816f1722105c1b042f19722105c0fa85990a6e0bc41b0c66f14462b3c87b42f1829a05be00f8013171a076a0a6c2cb05e20534858816f141d053617883b5059605ac005855d0776004c1b087090dfa0d745138971010221fc0a68267111a45a404e81671eea0a2448188c314de1a821aec55d09c60d741cd436185e20ed4165800b0aba05c41b084e3073719d47a5846086c3157400583bb02d6289c040896d0d7e089c6f642f182d6002c2ae83bb07be0e6c1788a2701020d842e7896c86c30e6c1ef853305e20b2c2ae83b508e6138433e816b07820efc38486fd11e225c47938903065e0d841dd8f6085e30e6c1da82cb0aba138c17886118bfe282c4a645ff8e2e1c544b342f18aba0ed41cd82cb09c6118434483df07820efc04b86cd05e21c5447781c907760e746f642f18aba1184473894f012e1a2435285030ca60bc4349881f0efa3b32230c46112a61bf44a744618e2a1c0c4b7445f91721c54460439b876a0b2c005855d0736138c22f8461055e14dc2cc88b90e06231229bc00b08c20abc16584e3076a157420c83bb082214dc2e485870bfe2cba2e4c96b0e06253229bc8bf0e2e22e2230c68707820eec1df863f0d99117e1cd82cb09c60f7c29983b5001615741dd845f072e2de222fc6690d0e) (ReplayFast.packedGroup 6 0x219407b8309058e06ec161912913ca232c03482630bf2278409c414d8aba289c2c78b030336022448a83010cfe0eec035899703fa22640dd85e70c4617a206dc089001615741a780db12261c2c48684a3092e12c425689091216219448383c5089e044448785930af611e4458891108fe0bfc0f187d90ffa1dbc2b5861522f5036e005858b0b2e036c0a6890e869f02242ae834f121a1c2c4898597120e022400584170b16243c1e28909094613aa0a6c14d12110d762c5890f001612ac48483c50966241a1a7c4a306c10d0e42a870b04250cce4b5870b12a5077e20b84e683b70e0c3c241d98112157436c81d903b61d1c0ef86f1122a0ccc2ae86f105f60d0c00985f7075d0d0e2ae86f112020bec1d188ef066e0ddc33082970d3a1a041df83bd069e23641bf854f079e258416a82ef061a0c3c1a1825b118221c43bd85e303c620d43718f3309e204442478942869f15743788345842e24021a1c2ef061a0ac40e188c086670764044855d03be1bc448a86d903b61d1c1998357075e0a2c3604333860a1574378888b05f60ec41d1838100f622940ca887085f70a2c42b42f1860a0df41a783ac83bf15740ec86d903b61d1c044891703be0bc41ab82fb075d0bc61b081d90112245c2ae86d903b61d1c17882fb85162162178c6d90aba07640ed8747012e022448b81df0cf609ac18283b084d7106420b82e506fa18d20efc1d912da022448b855d0db2076c3a388f105ee077c186858512c6163c4ad90eb103a1fdc58f81a311b5077e46181df12720764478855d0db2076c3a3849f04d61284461895b12da0bdc2d290eb0a9e209446d876f0a5909ae0ef893903b225b4478865b05ee0a5c2ae86d903b61d1c24f85790b1a258c5cd81e30d021294248869310e6251440e811107b61fdc79986dd0ad5077e0ec896d11e2196c17b8089122e157436c81db0e8e127c005826b12c61a4c40e87f705e2230c0f182fb0b1a2e6c0ef83f3148621642b5830f07fe17ac46d42fb918625b417b865b0d26207c3be895b0b4a071c25782b510e50bc62ae81d90db2076c3a3800b0b1e166c4ad83c5173509ae0ec855d0db2076c3a3800b0af2256c1e285831251077e0ec896d0cb60e94412876f05ee070c89441db8df21bcc4b641d98db215740ed81d903be128c135810305e223c40058497095a12c44a2892910e60f1417a895b0b2615ec461827712c5040e251829f02050bc62ae86f303b2077c251826b001623b424b84ad09622504492886f03d60bd42c9857b117e257c13bc06b07b604ba135c9390de624d20efc1df0de61bd44a641df92d21bfc4a841d98b2e162c0ef895b0db2002c20b8013003210441de8929078a24e40ec85810b3212ac249895112c6230c0488a43128a143427983db1905077e2c5809703b61b642ae86f503be252425181030962162c47484ad1242128c4988013003200741de886d020e039c2c0859912aa024445d806b106e30920efc5970aba1bd436c8681082e004c00c8411077a077c13381d9125e12ac249886b0b3224f4286858111720244088894b00d60bfc1ed81e314e62bd464188010dbe1e3a0ecc09703b61b6425181030962128c47281d9038e09aa0ecc4a3092e24b42c581d904d7166445a41d990d2007c0098019077a07d403581d90122312c1ed85811265099e48f84a31235077e2ae86f5012e076c18886d9001611641e2891f0b02166449188b30206238c0ef84971239077e0e382f303c6002c1e2865d0d3a113c0ef872f0ee20ac40fd832d03ff098c1d741038d0e106420b8013003a12c433785030d6e0df41a790d50206288a0efc5210d02200431b8b1f052e0a6446688e311ee0a041a7907e83b71b64044800b0aba245c17886f30946244c48481d58b1612b4487814d878a241a044c00b0aba0e4c04486d90dee0bc40a68a67095a128c2c580ff925203e649c83c512b5022604489710aba03e41c9896d05fa03fc4ad865703aa3d3c0d041d5811225c42ae80f908e60e4c4b682fd01fe256c0ea8ac3092a251432b867f22d643b4453890306e20a6408987310aba289c0cd859b160507564b6800b0aba0f1449c90eb103a20a43fb8f1d034245ac45390ed12060754248894483ab19fc0898a77034b15741e083bd03be15dc56281e707b62e3c24084f122b9068651385e30bf217d45c78ac5028f079c40940ff834215741c980f9011225c45138579158a11cc4b682fd01fe051c581819b15860e342fc8a310dda45ac35884f10a0a229c481894506e20a641ed811316f906862ae839301f202244b88a2712da03fc0a38b0303362b0c0058b8f04d60bf41de81a103fe2c6c1fb83f3037629bc3148e3e83430bf43b888290d260f041df8653042e3c9c481419b944e078c0f08ac50a9e2e3a0a3c55d0b1e289a07fc0f90aba0e4c2c68a2681f302244b8855d07820efc07c85930cd615ec2c588c31e4e258c0ed896905f209dc0f189030d06125c258829906da251443981111e661dac0ff84ad148503e6044800b0aba256c07c80ff03b503e6044895b001603e44a880ff895a24a41e284a3127103e6044895b0016165c49483c5127212ac0d2887281b719b407f40898aba0f041de870f0342022407c80db110a15040ed85fd1462162c4a5863b0d6225242cc88fb11720ccc17c81e30b2e247c1ae84ab10d6)) (q (ReplayFast.packedGroup 6 0xa047aa83ae822b0764035855d01d22e6c462807b11e625bc180865501b6078408a830f029a0eb40cdc32d03150536180867f07020df445489050932251c1d2811314ee20a208ac8c503c221d4086c265224901ee0ec80e912de195404b80db0832105c18282f10cf20f3c35b826b11ba140c1d881e105d6098c03d912510e901ae04b80e901b60764005855d021a25bc124895d1736231432a8115079e23740f0806b11e619ec252826b10ea0ec4131912480d7071c035813d894a21d2035c57f00d61d9a08ac95d12de2314187830510ea23cc2bf806b038e20942d2876f0a9e1b0c46e410d81d2036c08681150026006406d80e9021a0c3c048800b027a0dd40f7413d875e0cb4086830510ae211442992191091045606d830505de0a2c14083a71eea211442388490ff2062a086c3cf1e720a2c42b884510a6211c32a81c5058503a606d81d900160c4408684a301d2162c25682491e720a2c08a40e9821a128c06d83110d0e076400580e90c5e0eb416d83830a0619ac256824881d3043425680e882070e5c45d81c9115903a608684a301b60764005813d020603a4124893b11e6164c2bd8497096223144b2894710ea0bcc13b413d865a043425180db06221a1c00583831e72098c1af8b31027a1a4436090d507fe05bc411819b033e0f1446688b3029a238a0cfc8d311760534474419b916a233c0a688e4827b128c0058593050a0456429884b078a2132086c0db062207642ae801f0026006400e810d06663ce408a82850685045606d81df0cda12ac09e83110aba076408683331e721a1c1c183ad04c60d7c598832d07820ef40cd8115064e168c2fe819f0e1621bc45f88d705ea062a0cfc86b05ea294a0cdc4171e4905d61a3892e827b129c0ef411591ce1c2c476410d81b6076420b810d027a0454074413d86223ce414585971095043606d831107de043409e858b012e1a1c06d81d90016106420b824911e619b41788634827b036c20b83831e720eb41458f25109104361f780db06220f3c2c581d90016043422c83c50492234c1c18279075a05d445d410d87de036c18883cf0b160764005810d09560924467838304f20eb40ba88b4821b036c18883cf012e1a1c0ec813d0b32140c086862f10c2217c0bac32d029b0bcc0c5413d87de162c04b868700160f0431d866d049212dc78a410d85ea036c18883cf0b16025c34381d90b32140c2c0862f065a04f4086818b11a504f64628f39025f0a2c422410d85ea01ac5b480f783c2078c46a40db83b20224005855d07820efc48c80db11c203dc086890d0e16244c2c5858106ba243c488886505ea04bc1e289090cda3c9c2cc88f511620cdc0f18b70825f022407b810d082e241c08ac4a709cd043607b808901b623845948089021a125c48584a31212002c1e2890f0b2611e445884b105e62194035812e821b128c48481d5001503de04480db11c2198414b81d9123215741df83bd144e245438382f7121a03dc79a88f5066e043448583d3091e126444c849105c6219448486ed1cbe3dfc2fc8ac50ef62d945c7410d8aba02240ec891901b623843308a27122a0bdc383890d01ee3cd447a83370d3e045408685e707be17e409d8b8f06e620847c7410d822a022448a855d03b2246406d88e10cc2289c17b8707121a03dc79a88f5066e0434561800b1132129448483c5121e15e456283db10321f2c34941158aba02240ec891901b62384330891505ee1c1c48680f71e6a23d419b810d1586002c4329083121223841de84e108e222041b180e31d0a355a086c495121612bc25088651212039c0cf8f7e81ef02242ae89150e0e243406d88e105ee198414b81d9123213c4282850912162264089810d11ea0cdc07b8865022a2b0c0a6880f02790536044891505ee1f543be8f7f027b128448441158112245414b82f7021a23d408a87db104e426a08ac089122a044c33f855d144e076448c848107b624444cb85f5034904360898089122a19fc2ae8a2703b224641e083bf0d623c9c8768a310bc617d45c78ac506f2079c3a982cf0ffa1f6c409880f121e19dc48440f78112076448c855d122a1c1c48685051216142444c811309e2036c47082f7094a1f4c48440db83b2022448c86890aba0f041df829f01b6245432a8707121a03dc44081150a063c9c34d88f5067a0534485810d09e2142444c813d022606543c988650fae12944078908821b02241df83c103b2246408a8f2711ea0a6406d89150caa1574383890d01ee0cf4344829f0a061a6c0b5867f144e002c0ba88990bce0e3c1ef818d0bc617e42fa818f10ca028c5c78ac5021a0c0c1b981e70f1e1ddc41982630d8a171405b41758112036c48a86550aba1c1c48680f7039e22020a6c1d90112246406d89150caa1574383890d01ee22041de83d3093222640ca8864822b022406d89150caa1574383890d01ee105c0ba40f7811224542ae81d91232138448480f71586125448581150c7619e41da890f1132044c2578865060604c43e9881d09e21fdc0d086e6822b24545618495121619fc513829f0d120f041df85031e4e1a6c47a8299022a166c2c1890f16062b1429083011472080207bc08909c2242404489150aba289c14f81d912321a2400583c1077e0f1448785790cf2163c56285031e4e2c0c47a830103360e94412876f029a) (ReplayFast.packedGroup 6 0x98c1d84271851222cc1388927060201ac49482e31242195c34988250ede249c45989210a5a23342a785a484e322cc36080970a2a0f041df86870b16125c133806b124224743318929089e19a432886ab11ee0bc448382710506085c466427180d624a4343809707820efc33486510d5623dc13e86cb04e20cc4046427d80d624a4343809707820efc33486510d5623dc14c869b0b16248431585e30b0209f2178c6c100260bbe14582ed8dd20eba144c2890b32249a144c5850d820a2404b806b12520b8c49082ed120e0c341d78609076218ac17286ca85db195c03589290aba025c17e86fd0d2624ac40f8ba50efa19d476688e285c719c414884e321110b5649b8927078a2562167c867078a21b2166c6710cea23a2165c29f0cea1942159c7170ab90ac638a855c85230f041dd85d70abd0a1e308890d122a1c4448941a383460e6c486428185a20b6c1d8427784ee1bfc37c894e84ef0acc4a6426b8cd22e9212cc419078210445e3424d8ce62e92107cf5309c6083a125c2cd04273c7440742018df21c444a941fd87e60fc462e41f387820efc14f87e683db02dc1898e3883bf08dc1218cde83b7336c1f88cde81130224035891683b301ac0ec897083ab17342e5895a839f13d44a341c7837629ba08ec4cd0239069620d91188347145416541a18cd60c9a0cfc0291339066e3338b3c83170bd47bf406f80de27fa0b5d0bd04950436380810c82630c0c09841698ab2127207dc1ed01f5053628f921280d71ae403541478c4e09320a1c02b1ce104f68ec900a825f133489e411d8c8e48f208bc02d1fb504568ec8ffc821b182c50d40f7804a38c2074c4252465038e21785b281b7009c54c407b82b21f3a035c0db0aba03a40358a9501c60a2c03d40e381b61574074806b152a127c13c8f39060a0ebc19682ef05aa0e0c22980e3029a2302071c70714a501ee00f80130032007442b8707042501ae03584af00f6036c0ec80e3022a21d407b83af021a0d440ca888e821b076406d80e3022a21d403d80f7001624140ca888f022e0dfc1e7810d05aa02dc12c4117842e237208ac0db00f603a40358117022a0ebc097811d1202085c46c411d81b603a4035807b022e045479c830504f20bbc32a80db075e0cb4035807b0b0616343498375033e207440f862b0fee1df42f1811d117a051c455411d872e205c15888ea822f09e4131828b0502215c42288470b1a195414781c510a5038e03d80e901b6038c08b838304f205ac86a811d0516215c422884906963d0208ec16b02d20eba08bc06b00f603a406d81d912de22a407b8381075e0ec4196830d060a2314479858d1eda071c4ae40e380f6036c0ec80e311520e0407b83a311bd043606d83b105b20ebc03d80970832105c1df83510d6e3ddc2ef40f78516216a071c07b01b6038c1c181db074604542958893042e225a071c28b1086189c8b5407b80d603a406d81d90aba006403d8383092a03dc33f87051282038c131810d11da0bc486a88ff15620a64257886f060604440ca88a322d614242f1811d01463f9c1298285171622fc0f08f84821b03dc035855d0e0a0434257886e821b03dc035855d03b203a403d870501b60e0c08b83ad065a2d9c086411781ee01ac2ae870501b60c3c182886f11da426c40f877d0696043614883d481ef157407480f71716259c0ec807b01b6106408b40f781d2036c07b827f10ad03de074896701b615740ec807b07061a2400583af07620b4407b80690fde0324598897681ef03a406d855d03b201ec1c183b1060a23bc33083bd078217f44b08089061a2eb40f182ef075e0cb40e1899480d703a406d81d90aba0f041de806b00f60e0c07b810d07620c3409e814311b104f607480db0aba076403d838307620c144778089061a2eb4177819b075d043607480f701b6004c08688c1050a0272086c0e900d603dc4b3855d03b201ec06d841903ea04345c581178bba173408b8345025f0e0c358832b06a205aa08bcf7500ce0cec480410d87820ef40a140f781b615740ec80e900d601ec1c1808907820ef432a8705124a038c13180f7075a0cb408688bf0602045c0a18b8a822f062c10b88ed05e223fa086c0db0a52038a07bc3c1077a0c3c5d8886f224a07840f18b8b0bfa257a071c55d0e0a036c0ec80e900f60e0c04483af07620cb41828bb11e8223b203dc96f0e0a25aa035c0e901b60764005809700d60c3414382790b0a068c1d8896f12ca23741c0837d04d619fc32a81e7115224142c782490cf623cc17b8997027901ae07480db00d601ec2bc80f7118222f409786550cfe0e0c79c83a3075e0454177830f060a0cb4455885f115a079c14b8693103a207c4d0877d11222dbc28480e3031e05a443d40f781ee249c180884b05163ce41d78115060a0cb4466818b11c503de2bc83830d12025c005801f003204341878499079e3ce40f9826305160bb408b88570caa129407b81a11e3a12a20d0cf4907e6213c4218819109904362bc810d10e20bfc17d8f39075e0454182832d029b23640c588ee821b1954180814d03c2068479c83af021a0cb4182818b10c50686131828b224a21020a6c655029a098c140886111aa078c892414d9e720ebc182832d022a3d0446341159e720b541c1845280f701ac07480db03b215744b78b9b118a01ec479811511ba))) (q (q (ReplayFast.packedGroup 6 0x4563448097115d044e4b388ed022a3db207cc091083203e42ca859b0bb503e607c811304e2087c1af4115957a255a089c6890d4a082c08180f98d121a94105826f08320f04208906901cf00845c04091810a083c3608419002600641de869100d603e407381d901123e441c18311050a0a2c1d680910bba25a41ab821703420752073c691010a1b0420c83c108220ef433480e706220ffc0cd835b174a0eb41d782e1050a0a2c30285770b460a8422b81a081cf1a44042841901ce044c35282670bb613940f5411381ce1a44126811281cf1a4404285930b1604543348013174a475c07341158aba138c0d1411389c6045207cc16f01f2021418b86910832044c0cd835b04b20eb20b7c0850956157434880890cd212c46d5816f01ce2e9408a858b0345039e1af802101cd03e604284ab0d22092407c81eb02e903e604284ab00d61a1c10783c1077e066c5068651034219a407c41eb8aba0214343820f0112099c334820b174a06841af8aab0c3607aa124c085095601ac348820f0c9218ec0ba8ba5011203e450681a082eb021425884ab0d2207646d581a1022b07642ae820f0d8209240ba86ff0e0607ac3ef835b13ad044e2ef858b0bb902ee0b280a0810b02ec04286c107820eec00c84110aba07643388113157e066c08a82850d2a0c341d883af05ca0e0436580bf019208342af4115810a15740898abf033602ec2ae86c1157e076420c8411077a476413583af04fe42ac55a811484d719c41e083bb003e004c1ac86cb1e5907462718690822702140ec811309c602ec33890890521044e05d808503b219c42eb8291012e157436081d30516074405b8755010a15740e981d907820efc089420184ee25bc100896a82271b341d740bb822602ec126c01309ca02820e7c24d12a6073c454424d849a227c279889c849b13dc27c893c822702140ec40bb810a076410780bb010a092416a86c10026044c17787de82271bf42ae40bb85aa083c0428249051207aa042c0850176044c2d486c1011209341c1828507610936044830d0b51085e10b83f307e2323210bcc8507ee3a920f9c2110b51044e0f984df0aba044c04280bb041e07ac38982d483e7044c1c980bb032f0a1c2ae41138d121a9410580850176083c0cb811311d20f1447284df03e61572105c3c1077e0b2a0f9c8ed0e22239a0cbc08505aa2454126838304f9044e35280850176083c089824d03d61f7c1c1855d0e2205d489186c1054e12ec4c28eef065a0a140818f6c82270bdc1af826305b60b4405d855d0762044a042c0bb0d120214352827103e60b4416d835f04c6065c10588ed05ee085c48983ab1dde0d6c196886f16c2222210bc08504e20d7c1d0855c8417065c10587130ab9082e10580bb032e021413886890d4a07cc47082f70aba044e16d86a5050e1bac770850509e2226448581130fa6137c484420b850602120cdc35f04c60a020cbc08504e20d7c13182db05a202ec4b3827507622452073c21f1701021605d80e7032e02140444083810641da042c6c1070601ac4b682f7042e240c04289df066a066a042c06b07060a9c20c832d0bba082c78a83b5010a229a105c3bb0bd2459410582090761021617b8419078213c4282894502263db43e981bb127219dc042421780d60f041df86b11e4e3cd436891230cee13c445389451efa24e20cbc0bb03172a542ae40e780d623c404483830d1207cc358890301760f041de855d01ce17f410b8b8a81cf0c1436083b1050a169a05dc6c1012e02ec145806b01ce09c44b6818b032e23c20c5c6c105160e0c777806b012e09c443983c1077e196c84d881f0efa0724793867712723dd4196818a839301ac3fc827903373d0446140e7817601ac360828b07063bbc073887312da256c181857f0cae207c3be819b11e245fc19683ae83371b041458197860a3ce2073c6c101760a2c1c18eef012e083c5d2824d0ca619d416a8d53053e065c1e282cf059a426c18180e7066a3dca0cbc8e51262072419a8f6c8177025c107826b01122e9412682711dc202ec16a87df0336138c0cb88828337083c15882fd0ca60f141668693103e1df40cd8296856319d415983c505622392159c2cd05630d0414bc4e3052d0a7e47c83c511f90a5e44183c5110d09ae04b826b04e20222135c297041e025c48783c504d6242214bc097041e15742398ba5049a19c42a383c5125e1c5449b42718ce22e92135c24d0111099e04b826a841f09c404b8267041e0a5c14f826b84d6022214fc20f04ce241c48f82b1124d0a5e483891f12561c0c2ae427184ce241c107891f05662492133c26705e2004c176426785e21b0413f88cd1aa60b8a107c271124a083c493826712560a2637c855c84cf09c44928289041e249c360855d0e26241c142830d1e71083e1388515041e24ac03584a304ce24a4258829e841f0a242c389230d060c5413889250d8201ac49484b110ce15742c984970e02248448e890702220a1434a820f07622334471836b03ce2c7c14b8b5285130a24178c06b12510a26144892704e2249428a86c1096215742518267053e24ac380890706220ffc53588cd05c7085c47b429f8aba219c334892500262e9414f835f177e238c30f80e7169d0a26138868f0b5209c4492855d00d61c4c37c8929120e24ac141c67107062e9413ec2d106be) (ReplayFast.packedGroup 6 0x9de28f82b109e209bc907851d09de03aa04cd0d904ee026485e82b50586146415782ca8587334402e8e1a813309dc86c82c301320b3c665909318910b3e17082dd05a213440b382cd07e2483c3df87c50f3e1edc16a82cf075e021416d42e1998e424c62242dd99ae424c62a42db8c2e0e8436d871b0d7213b4275845908de12848a882c9146634dc1a68a6c85a3314c8498cd481330b3421082d11c0631246ef8d8f1c0a37fc36d82210c7a0262168c2cd07720fc490787bf0f7a1f1c3cf876905aa0b446f48de52452362a168c2cd05a20b3a16ac6d522d205c4011921085a30b447c484290b6a37da168c2211b190b3e62791c319a10b0e166842107ea0abc16142cd8a3a146470e42c39c0638146ff91ef0b6a1b6c3e285551bbe185c8ea42af809a0fd42108029241e00fc09587bf0f7a04a43cf87a9146e0f2469a83e084ef436401082af217a18a415a82c30a3a09dc165cc0900ba314a161ccd700ba388a15ace0300ba332a13bc3f50842483c00f82770d0e1644589811d0bb50abe28f82b1099605fc86c82af0567059c5c38f9f21210abe1d782af1b16331c07582a1087a14741ce831b03aa3d7454042af855e18cc1d0851d135e0acc66580c118910ace1f88a8f0812088462342b18daa05c45c342af8c66147412f8029025604a41108d36855316bc827424d80560932098c1310e390a8615d808c853f18647024297a17a377a04ccccb1bda026469c4291996a08646c7423b806233f45f0823a8513334c10c8e00850f08940334285887645247d3428382521e22140c05d193109fe2db878a84fb0fc4026802902563584038873b079109ee4f4819d107109e641d90b30e821eb488a412580a6463430787bd0f763b7c092883a84ef1f0439b804d005241c4124c7bf0f7a1e7c3d483c920020f8a0f5c43b03d6092213ac129151909c676f87a90c5a3b8c7f5909f1306079c3fd426f805201341f884210f7e1ef43e0879f0f521cdc51b83c9226636d487f853f233909ae316873284cf0e6413d425999da274a126c3b90d4e033c3af875b07ba1c8a124c43b228e3bec0ea4241825204aa11fc2250119084e30f8ea080bf10fc8a380310182017a107c51d01d5002e00584068417002c2ea420180162d120ffc00b05b907f60058ad4830f002c0c341f7801641d20f5c00b0d51078e005839483b3002c86141d5801610720e9c62310a107468849090839f3c0c90e41cb9f1a042a0d1c4270345035e0b380d72215072687a8dad2319071e3d08aea83473c146d6847c83431ad4194419ba05e0f2207ec00b0b720fa4311843f05ba03f459c856d0bb21b1c5ae419788d602f20c5c475001a1e62084c10921e633d20bacfcf090614320b7c04d1dbe1ea48b0906d1ac1049609281e707ea3cfc0e582ff08a1058e30c8155845200da03ec00b0a620e542e08e5b19ea01f436b40fba1f600ec207923904120ea451e855303ae288c07d411588420fd47b38ebf229a049479f85210cc61f040f18737206e0bfc0cf40df81be038c85b411183ee2a82083c3c90c5a1e72081c6170da504060eb840301f703ec2d040ff88420fd48a68f671d7e04943de87c10cc614840f187a90e6e150c8f291a5033e1fac088821281fb002c2dc843f168e41aa053c047084e1ef43e08edf0e6e02a40539145211e090411f810f1dd503e6299905481e70cb4194833881df19dc7f740d39c6e024605b8ce0811307f471f83f718b5000e079800301dd021e6d6808e810b002c0b184d101a6424456b8df91e1600e486184eb2026141c5a08101032501e61fa8ada80d70fbc545401984622c5a009c2290119002e00580130032022201fc421241e31ac1f1401f884201e4223401d8052267a00cc06b0032004c00e896d094e024200ec01908de1a3c0098417003a13ac7a288f1003e0f041df855d093e3c9c0e4401f8d1e007c00ec0190946128404240198726004c00c8383007e021c00e83b1075e15740358305061a2eb41968a5e803f004c0c5401d810e004c360828504fe007c035801d12d9021e009801900d63e44845808709660242043c6c1003e0a1446181c704fe236c49c841710e60bfc5c4876d0efa0ad407e88f0807f006400986c1051601ac01f858b0b2e03fa01fc06b00261064042896d0b3616342ef862b0bf2007200fc6c108320a2c2ee401d918624e446d81c70cb20b0a00cc1d90027024404381d1002603e42ae40138d221b041ad801913ae004a00cc69106b63d6c36040138d220d6c0ff869106b60ebc1af869106b61b040e8808701220fbc20b801f00260064208801d04fe354c2ae82010d0e19a4188849b094e12cc2048591221a14343d781d7007e055405f81cf0206313c66881071b2a437c69f41038376045484c81028227057c0ad8d2c81f3068c2cb81d2812f00845a74087802605d404881130b3a1b04043809701f205bc142819682df07bc3604113802645a407c8097055e05bc08986c10aba0a1c03e83ae8227025c07c82af0d121a941059165022a040c114811301c105be07c8f4a822b0f041dd8b8482271a24352820b22ca2ddc13880370c32044a04bc6890d4a082c04886c1012e166c2c685971dfe140c2ae81030ca6074408a8f7513ae05bc154819a82df05bc40488c9058624020cdc8e711723d044a7417589c602820b7c45f1161)) (q (ReplayFast.packedGroup 6 0x386c0bf851f1a8600b408386191c45041e1f88421229a3afc3de84591dbe10144d98d9681e300b402983f121fe04a439a8733223627743cf811b22a101c61f885c501e2463411387bf0eb21e7c038840f05fa32846049151006211648738cb50d4e33448e48cc9045e02740638cc680e30fc48c687c10e6e1ef43d487bf0f3e089c30785c5084201a402680291ac244cc87f8db500e228dc7b38565025a113c29d84630f9a1dbc0fd8263016e07bc7858ca081e3089c2e28cd512ee02dc89c80df84c6032e11482a081330264078810701be09d406585c30062087c87282768197014c21083f5004e103c13c90df21fe04a439a87330e6e39cc03a862d0f8205cc2268199056a059c06587890a2a13447db8e968197059c265851f080a032c0a742b5a1b236f213cd0d91ad109d686c8e00820f026413a82b50596041c0639139050d041e083802f07e2014c57b8c930a3e47fc1f884e9241e05dc3df8279187d0b2e04c8275056a00bc0d183f100a62bdc728851f041e0fc4274920f02ee1efc6d182798f3e2762083c1070a7e0fc40298af704de483c8a6862d0e661e7487f8db5146e049c0ce8278856b068c1f8805315ee38646f3817f1a8209ac85e8c5084d700b40d183f100a643fc135811484eb387c01f851d1d89099e1f8842116c6453417d811b0f79071e07a822b00cd03e61f8805304f643fc1368733023628da078c09900a609d407c80f1038e099c01090bd21b218a463f861315e616d411282431f2a319c36d86d502e231e47d78fc084cf43640e380a3060e3b8c76f87bd01d2136a12fc21f05e1071e86c8c7d217a436401891691cca08ac17740f181f2014c01083f115ee03c485e81c7020e14cc31491f322de178436782cb044a02f2083c02f07e2041c17d41c7807e147464e40f181e2068c07583f1061903c607c803f0146097428e83f105c603ac64e81c704ce08d420480f0807f0fc40298af7005e13a4907803f02f61efc3de879f1dbe1ea41e383c91dc6260c29c81e783ce203c79b856681f3436407c8c49217a00c46ef916904bd03e6029842100420fc457b82b5217a18a42078c53183a313c62a802d01260b2c30980f91ecd0ad61f8805315ee0ad40d18de5188a03ac28f81c7081214741d782f7151d0ad61f88c531bd2386c71184090a3e071c43b42758132014c21083b907ea0ad41818309081e009c83183f504ea35b4186cff723dd0c262079063004e35ac86f90ff025206cc6df87351ce61c840b3880486070fd40298af704de483c8a6851d04f6182c2999234856b0fd4029802121b20c0c701840f1c0a0ad469c430387ea014c157802915ee147413d85331c46068c08a860b20aa178470e86cf05950c0603a80da85fb017405b4277a1b238e206fd0d91d39026604c82fd01be09dc140d0d919f909de13b805d0f0e3a7213bd0d9081504ae01783f1009a43fc0948735025601d43cf85150a3228dc68a84592392101403380db1981037e04c82fd01be09dc60b80f5050d09de8e18281016d037e20780df12ee02dc89c805d04ee0b6a06fcd1b241a037a17eccd31c3e436402e80b71c010bee21083f1005e3d9a0a4c51902910bde13380eb073a023217ad0bd1f0e303a179ccdb044233a20e3c3f10562071c16a420b85c210f4265820a85c3132c21e81d485bb00f42a890412069082e2a89035202a11a42708fa681af103c01891c321ce328466886a71969026606b8098826316ec72d40d7841604c485e80d705ba0b8402e90d9181d0b86170878718f90b7620783f5009a0b7402e82ed21fe1cdc3e091ef20c63402176d063194d0b7616e90d919fd0b7620780c30f0e027c6b58e9902ce047c6df40d7881e42f4210802107e200bc16e82ed00ba305460d8ad9180a14647a886130db618a42998b630c7a44245898fab08b2035c60342eda17a30640619139044a31c216ec2ed00ba037c126c51d0a32346206fc04d005e0fc421083b9241e04ac01f87bf0f7a1f0413781290d06158c3cf87a90e6e3d4458a8a37226614fc0d980de8263082c09882dd049a147428c8e9b1e52325a126c421043e03ac17880311e5245a466d8e37075e2f0c0199093018210240d989ad1a8e09346cd42f1a1b2316216ec2dd07e2483c3df879f05aa0b3a161c6b9238904c616e83f5009a04c417882c301d60a3430b903e85870fd4026813105e247bc12c87bf0f821d6439b90ff20c6351c292808d058638dc0428ef51b350bc617782e304b2436475042efa0c638ea12cc259051904c61fa82ed05de483c09887bf0f3e0b52177c4210a3a1464075826f08f904c601383f5084204ac90781290f7e1f143de87c104de1e7c3db87a90e6e3d4451b913300f214fc4e8808d01d63d5c1ce86db0c26207c09842ed85b60b8e28e85191d850b6e013804d07ea1084095803f241e04a43df87bd0f8209bc3cf87a90e6e3d4451b872b2265082e010820b05b642f4049851f05620b2c21e822518190b8660c8f2919fd024e367809285bb147426d42db8a3e0ac4167c21f047d0b2e28f84cb1f4e075408ec11d20f9082e105851f056213c416582cf00ba418c168c22519d10b3e83182251cc90b2e1fa842104de111c13bc51d2445082e02683f500d205fc13b82c3099640c42368cf504163c1c21e80c88587087c0758d471c760ad687f8ced23dd) (ReplayFast.packedGroup 6 0x1f0439b80bd0212013407f80951acd04261108c5e803f10f400f403f855e00a451b827b0cc600fa083c04d01290166204805880af015c4cc40e589aa17040ea407780ee428a06eca070ab200ec7879089019241ec314919b0752082459d8f53164a06dc90540d7a3c63252065c0291ea102b61578e98807f14641f880f1211e0674093883b21662912019c2ab14fd007e28f84cb1f4e075400bc0930239002e019800b002e089c029801f0042436401f8dff053e2b9201fcb7b03c616fc2e0803e8017005c113800a80f302b423a405f9a8e366c08f8e368017007c01090d919962dec21f800b1bfe14642078d39238e31240128240801743645bd81e3001616fc01fce5b2392144200fc22707e2007c0298af70bc6008401f840f1a7e03c4627803102c243946f2403f87e2132c0f1843b0a3e3e9c2df85c1146a396c3de91c9229a1874065401f844e007a015c2290179007e20783f10bc6007c01f85191e361efc3de87c10eb21e7c3d487370056098c13e90bd1812307423a86a7015a30c201fc5c519a2062c05b401f8b8a008426581e30876147c7d385bf0b82396c8e48cf50056189c15d86d70ce219a400f803f081207ca01fc5c5181231544bb86190a3a270200fc62707e2171400f851d12e500ae2e280b70446331a00bc02100be103c00b803f04f209d486c805300563a5c8f5873f0e821d6439b86a7012a0ad487e85c280572f8401581e30a3e16fc2e08e5b036610146ac8dbc807f07fc01f80790b72014c1dc90d90c46035c8f5873f0e861d647da80dd217a214408c8c230d4e30da06ec17d0a32028c07280dd0062041c63f40dd805645a417b81ab035a037412b410785e203248e5913902be319a072cc231a8e00c48b4822b1aa9035e86c81ff18f200c485e91691c6e020e11580bc80f3009c1fa805315ee188c86c83f503fe014c2108d6721be04a404a8dbb1ce61ccc0b9816f1e6a46da01fc05321b237fc69c817d23d61d043a187371f6a381404a8c49006242f48b48ddf1bda057c8e5401780a6178c01083f115ee01e4041803f005e145428e82670c163b041f881e3050a04242df85c1002e396c8e486d68107014c1f88af71c32132c21d851f146a1ef4907851d1c4101e602983f115ee178c03c8083007e147428a81ff192e00c42049169017a039485e845901ad039601781ff078e1e7476f883b033206746c182ab022d035e0518405031a0ebc17b8dd902ee2932041c1ff00a60fc457b8c4f0c46102401890bd22d20b3402983f115ee34fc016842109d2483c0bb87bf049236543cf82051e06059c51083c70106039203cc1ff00a60fc457b85e301e2041c01f851d1b05017e01080d700be01e408d811503160bd208dc2810b8610fc79484090475045601090d90132336c607803122d208ac674407981ae017c20783f5009a01e408a828104f2030c23a90ff227202b439a806706020ad208ac5b903fe062c312885105da046483180cd99f6047c65d4079809a0fd406b805f081e1084066828104ee09e414687330f5244cc23d90d9051a1ce47da812901fa01e474b40fd8a3e2f040b991df1d3d033602683f5004207fc86c809919f6336c28c82591a0101e628c82591d3d017e06b83b907e2103c03c805f005e189c06680fd182e00c420480c70422149c89c83b31982019c18d89a881fb00bc4bb8219087e11d42a6913918560704022817300ce06cc61f815f019e0c6c82640cd83fe062c85e904323f2305202fc0d7005e017c05b8c17016e071c671405f804216e431181ff019a147428c80fd0812017c68c40fd83fe2bfc07e8c14819b0fc44f7920e80f30fc42f1842105b6147428c826f229a01e41318621101a1f5c08d8115009a25dc23a9139001a019c04d81571b0e43fc09482ab0e6a1ccc08b80750f522d5489980cd101d046e0ff818b1a3101e62f182db0a32147428a804d07e2046c0ff81250e6a43fc03c8d4c824b00bc03a879f146e0f2422c8533080a2c8c05e8d8301b6376208dc0b7022b04ac65740d78042436406b827519962dec07e40d7a1b200841f8840f020e049414484090b72188c0ff805f19a23c6c3df875901ad041e1f885e30842013401482af0236147428c81150c42041c40690ff02521e5c39a873322361e7c3d48a3707c61174767412598a2302457080fc82370fc4210804d055e146408390ff02521cd4399873722361e7c3d487c1146e0f8c1f0845d1d9e2a8412587ea820f35040ff8d3e81ff00a407f8f3e813316e431180fd087e451a00cd169003101c60d185ad0842183c1f8918d0f8a155472c822700520a6c0924033813201c40198107044e014c3078ae521b237fc0bf8d3902823124018811b21ca377a08dcf051dbe1ef40748e048067041c30785ad0066046c0f4840f21b210841dc813f05220a8482782cb19b6031c89c82d08597008402e8b97239a38da150c0310542336c65d80c70a4d0a8602e90931b350a46178805d181d07a6083822d006504fe21083b90042308c5a48ca72126102469381e9237a359a08dc60f02360504096805d081e4364653412d881e43646a340338b5a171421083b9004243646658b7b025a3124019909308120a4469c81e9209e37fa096c60f0282103c69c4107844e041a08dc027027d041e86c8e0280e302641f880710392089c1f8805315ee)))) (q (q (q (ReplayFast.packedGroup 6 0x11743f240a58016418c6fe409580a6002c85089b31b99022e1108e3480fb1cfc41d4077898609fa038c5bd01ad01be3738443099e075202fcb5500cd01564288e64807f1864916400b87b2103c02a826300de0d7c005803b247e3c3c84490e7018e055c01f83ef07ea0fc408b8c37184648e403880cf18f604740454055881e01541f783f507e2017c0378c591a8e002c87d820d011a057c03b8fd503b6422407582f702ce0c1c28e80a51b3501de02a83f100be01bc00590fb011a28f41148e3880bf01541f883ef00de01dc00590fb00fa088c1ec80770016017c207882d1dbe1ef487d8031041a08840338553006e1474081407da3c20bca03bc05f07b201dc02a83f500de0fc412f8f2a80df27f402a405f801628f400590fb04462c22019c2c90065015601f81672112002a021c5171c6d00fe207803f0086017c00580551e1e48fc0638c9f180e050430c8cc480bf0f64005805f00d201dc021800b00be43ec01f840f0bc601bc0a080f10c3243646e0406f8452349202fc00b008600fc02a90fb1e1e031c037405580aa017c021406f845230d2021c03f00de010c005923f01f63302021c00b07b2010c0348077008600fc037800b012a009409487891e1e43ec0108a3d16d601f46ea4095881e0454697406f808601340348021007e01542078da31a4601bc65b80950e6e1f040058f1b0332007c6d0406f808601a405180c91e1e002a021c043007e002c78780c7031e30fa021c055007e368c619800b1e1e030465b837b1b4207fc6d290f501d63b7c3de91ee807f00fc0378043001643ec068811b02c6050208dc40f21f648fc08d40d1807e002c87d89b31dbe1ef459f815480df0344021803f00de002c91f8f0f018e0492021c04301a343ec005406f804200fc02a840f07b2014c4d9817715ee1cfc3ac800b21f6017c8448f0f02ae031c09380cf028a0a64037807701173c3c06390fb07b208a463380d115de065a037c17713661cfc3ac89e7098e13243a087ad213e1a0c76f87bd231a1e7c01683c91ab214d40f2819a80bf004c005404380aa0234114803e802743ec009404198a608940b5403f801600ec01f80410f0e3c3c0638043027e017c60b806f0ab240a202fd0df0115010601f800b0076015420780411a9e281c2ac808b07ae1164037403f87b2002c87d8021081e017c91f8f0f018e00fc08a8caf1666305c03b811f00fa345201fc00b1e1e031c844815721f626cc0bb873f0e821d643cf8737022a019c51483d9001606ec2078d69185601dc2f1803e822b03ec005405f87b2002c87d803b00aa103c08a811102c204541ec805f0015045602a800b21f6023420789b30e7e1d640bb815b1452351c10784e88223052c67140fd844a311207cc17115b9015611190d9001643ec0dd8055081e067403380fd022234bc6de8cc104d603e415740fd80aa002c0ce804d00d2098c2078421016e35a408a8129012a1ccc39c87a91f6a44cc23d80fc822306ec02683b90222033c012812900de025440d87350e661cdc67e87210f521f0488d845d036a2a82088c1bb081e04420cec06907b2098c78780c90146017e02f81999e1e0324010809880ab098c02a8199001601047948c3e8333002c87d8055161243ec787818f018206641108cb8833328f487d8199044236ca0ccc0530346193428e8dc0831f0f6451e807682df396c67a405580aa002c13180411e52022e1e185c2808300f4844855b208216e40204055801643ec01d826302de063c05b806718f60e6418d814900aa03041068e9701162b1c11c8fbd0646269a0c7c0211e1e030404c83d900ed05be00590fb1612098c78780c921f60f64207803b02c3083451e8553081200440db801b1f76288c5f782be827f0f0c2078278822304446b4412d82d63032088c111195d04ae0ae80cf03660c6c391875b1fc1047602981ca822300a4136882d146e0f243a08edf0cc61cdc3d687bd0222451207fc223182d039610f8e0081bb10ec07240d789aa0752056c3af05ee26b203bd0d900e101be0268025025201dc04a404188ee43ec2ac803b0082008403780dd05d60b6417282e921ce0b7410582c504b6063c20a9121017d01c687d803b01ae48fc844840f21ce055c07d80ff023a01c4095860f045202b2095c2291cc901c61f88071039208a4638412784523082038c07101e208a46af411da47e103c87d811d024b08a4606411d8236050430786191a3d046e1148ca481ff019c08d811d07ea03fc6b490df1b79047664c8c3f185643d418d8177019e193a07fc05307e22bdc13181bb08420abc07f851d04e21ccc90b8d86823706ec60b8cfd241a0aba07dc62901f5035e06b80a315e1035e01d805f01ae032404e411787e20fd460741078442319a06bc0d7020d045663d8d691b7a047c74b4107816e07b417881410259035e05b90fb16121874110840f015b35540a08c6680bf3c3c064803b21ce103c2e290fb0042007c05680d70a32483c08382ef00be0a42083c519241e041c22681098c2e084a083c22103e1040e0eb8011036e06e451185770b4a16841f78a9e81af06ec05e822118be017c075851d055d02b687d82f72112055c01d90e7081e17140dd87c10f8e1cdc3b481070376042408181bb05c602b406b41078a3206ac0bc8115044230cc0838d22822b36a41578c348213) (ReplayFast.packedGroup 6 0x1441ce813f155205e40be8a2d142206545238167193e04a460340518a2e1b6c5658051181a32941fb8129158212bc50840518a2e05f4028897f15d1054e85e91691f5604bc0a980230a662e8c7b3415390a245a40978415001a066a077c40f217a108c28b844b0f7e1ef43e3879f1dbe1da407781b7073a07ac60c8153196107ae0be8bcb022a057c61641b799e62f2c63840efa2d205c401181fe80ab050428b8021005e015436d80ef172e06dc109812f075e0bdc554905d22d629448db81791b3506de0178cdb02fa06d41d782f7046629448b5813e836b44e40b88bbd019103be017851700aa1b6c0a08021036a084c06180ef1402027404f800d02ce138c2ee8faf15a616ac7ae8a9b1512131419d8da8836b00bc28b80550db6050401090bd081e280456580ef036a0e7409f81732152071a0dacce918ce35540be812914ae28445a0907881df21448b48fab02e215c420a85bd0b76003407784a10016396c1f38bd4827f295c09f8aa88283108c28b8021005e184c02a81411752061c03fc12f011a0bdc20791c31aa2318c094815f00fd04be42886d502e2105409781fd0bc1061e211851719ca05f44bf8c63006245a4046817d177a439c0ab8da5022a13140a541418a2e00bc0a080c3140244e404e809f001a059c0c384e30bc23ebc05c8105052a164c0864187818602740068a01036a06dc188910d21a20eb20a9c1291edd050601785170c26008485e840f1402002c0a981eb030e30646438c2d18e205f41fe815f073a48e408a8c530ec20aac76b8c4109a2059c7cf80fb02823c5a0c3c3b708461d2c06587bd0a663b7c2ed85e1179616ac27191a11f3e061c66141eba17a21447d581710b7a16ec2998571019607aa0a9c9f7081e42f430984230a2e054c60c8cb119e61d2c094815f03d30e747e941538016103c85e86130a2e05f44bf8c87185a31c40af839d03560ff43b092391dae07a46298c410556059c51540559c7642f463e840f1ad6002c0128129023e3a2c6df84d102ce027c7cf80c3029e054c67f8387008e1e240c9860707de03540af841500a908ce1d782f71539084e28b8233042638ea119c51701862702109c6db14022b2a107c44b02ab10e403086db0846145c3de815514061ed411985611f8645041f640518846145c22587bd0f6a3b7c00586db15ca05f47f5805114ae455427f85011682443412384c10d0a11fc55487dd073e1e3a0ffcfab225a15c209ac263046e07fc8ae8aa91756098c11b813514d1055621c80610c26145c21786db0f8a1ef450185550f6a158478f83ed081a0552105c00b1c6508161128e148407088405e41ff94d2110453241f38442087c66441f18912406a0f6c225198d07ae5858e5a83d30b04858830512e904062a9810083cb12141f241a3834607520dac1e5036a271c37d89c883cb27144e186f91381032e1fb80ca83a30ff40e840ef8d1a03ba0edc3f7155d075e2178512809f146402741d38d0a42da0a3c3fd028d074628784b4827b0ff409e402f947a00ba0e6cf35070a18020e5ce3f0a2e3902057c0af0396284c54941cb95762ae43788ab6839305f490441c7838e33ec0bb8dba838f05f40bc8cba836f26bc4e08701138906d638886ff1395066e34691a88087010c0754197832e0cd480c419793360cfc4d3410d94320a8c50b810d0e0a2ab20c3c1d10bc102660c38b250bc100be2dc81d3013203840178197044a381a099c1190656049608c82d306fa3cc41b4411986ce0d941828f308153011c21891450e7a02a204cc125005e16e40cb862310a2046404c8c4a8233065c092802f023216e43118851033504662dc862310a2065c017809981ae16e43118851004202640ff81191c52103c08e8133033205f44bf8d63023e36da0cccca9023e32f2099c1991ae237140998d04832f07fc0cb41ad9e36456477a41a38d6a0c920cece411a92263c6ce419b844a31a20cccd051b8a20ac7434197a10e10dc2dc86230ae620f20c7cf9919f5062e1468163808a43c20aac47b09f50196878806300ca080c34c831c824b435c0aa8125005e2fa404c4161871602e20aac0210132049686b812482971d8c3b087591dbe3b22092c02f024a42f471f803122d203841158e068283289409fcb41221904960ff802f024a00c48b48d05217a33740188ceb0292439c65e4125a17a00bc21381ff027e3784704817d0a32049476f87bd0896187c707413fa17a00c48b482ce825703ec093c2ab02be2892092c23522a9047628e85191d5d046e01880ba81af0b3c6f082211bdd029621385171dae456a04ac0fb145d00be51e80d70316189400585b9012a333c428800b01c2035c85e826306be062c609804d1c5233e401787490c4a414433885b90a9207ac68683b9081e04646558cbf098a04aa04ac0d70c4a16e4428800b01c2014c06b87490c4a4144338826306be16e42a481eb1c5242f42078119012a1cfc3a080750eb21cdc8d1811b21fe0fcc05280db1b71046e6bc8ef51a55045e7cd8f23219d045628d81cc81af28f406b41038d2e12ea07dc2c90cf61b3c27640d781ae002c07d83fb0132337a07dc0d70016087c5c08099199d035e05180d721fa059c07840d78016035c2dc81e31c92014c6cf810b0e7e1d6431188511dea0382078c0c9013d035e00585b90c4621443d240d188b6)) (q (ReplayFast.packedGroup 6 0x3473b8f17070e05cc0c981a9024203540af83eb19d215bc36683211cb614ba0a6ccbb03a233ec08f840f194d0436213810d029a3fcc76f87bd03ad0436023860f021a059c84481ff037b059c26884d9086a121c28f89d5225e3e9c0de8894821b183c023842703a2071c7f98edf0f7a4634572803f021907fe57281fe84b3332c314825909a2059c8738f9f001a39dc78b8387240e096c36a90c91cf23ebc24885c684b7332c6538ce901f604d212cc09505a1009e01380251a7101c621c807084af15f45454071899601c40ea851f090e06920a6c17302fa053474c424f8a3e40b2039c0cf02ba0aac039424b82be181a089c60b0c26044a124c0eb01d2184c0aa42418db603aa11cce39047238da11dc3071f2908e657282358c16186408942338016321a10dc2431e3d029630980a483470c9435981a280ab015401b421386be10dc1fc8b430c4e15cc1e8872900c90816661802f198107ae684802f1a0d076e7cc81da818307ac06041ff844e37fa0f5c43900c2122c243816083b710dc00a83fd168500563138573086e43c4032801504a2073439486010836107a050d0f1001a02820ecc6191d19075e01f8ea0827b082409e41c98842452a08cc4230231014628b805082a3002c744405180a2112a08cc427240502a67258519022202a471c4113810e03aa054c17d12fd021e86c80871d3e021c86c878121f608b47024087816e088c68e81510446021c0058aab0232326c759802907ee0b7c7628235043e02a40898e20836f00a42854087844602dc68e81510016088c08c8eb30a32021c86b8ec4833708b4666419598623f34629415184463af20a5c431098a056c0a58b7e827f435c74e4087810e273209ac15f12f5046608c80ea824b0ff42b9831d0b3e07d429981da8233088c760411383ea04f2086ce9b07ee325a077d1af1d8d021601882a480ff37fc1fb8c4e80bb383473782ab1ae901568318041805e010402a807f1d72392430a83a1027e02f41d7805d02ce422451d808502be35e202ec02f1d72373405e82370636017203fc055008204fc05e83af05ee03bc309807f02ce474451d815f0442353203fc055027e010405e822100aa1474077861300fe04fc17b83af008202f40178da11c6e056c18d8a3b030e2a0c27184dd19c243b47ae85d9021a0754256859308722a447ea808881df015409f8041017a00bc1108e5280bb2a0c10d8a6480ab0104131835f081e01545fa8d79025e02f41ce815f00ba13440b39089013e3e7c78b80fb1c22030c5a082ab02a2289202ec0bd02be42f46458129005e3ae46e680ef034e05cc0bb8d0d00ba030c4188ea281df1d8c3b080751dbe036c0c48e11247e343202ac40f217a098c1af8041005e147402a80ef09a2059c844809f1f3e3c5c0618e7702e62d041c3920703263cc4175812f017a05441ce81130c2628ec1a48a74822732544bf8d1681df147420790bd012a02f41ce811301de147400580e90f8e1da40d781ab02e6049461e8c8302ee046460a4125825234b46b8882b195a0466061883081df42f409a80c300160274756800d01dd025620786d510a23eac87d81710232049412740558a3a103c85e826306be01040178bdd1d3231e46b3812f0c2604a405e839d02be06bc3b1807500aa37fc06d82ab1b7613440b38094831310cc86e41538052054a0c3c51d02ee0624074415387ee3d9a09acdd7192a20ac68b4041808204d409f83af02a6060e0b384d1177a027c7cf80c91e2e060c05881d882a70bdc070851b005e280420781530db610bc55486151b3e18f46a541538a3639346e88d7d088a1a9a09fc6d516b604bc34382d905ca1a241d8810c826b146c020802f026a03841ce90bd081e061c36d842f027e0174061809d013e00340b380ef1ade18f46e1413f805e280420780e1027e13440b390891f3e03ec78b8b41221a28fc1a48a78827f03840178fe5039206340a9813e830f103c6478d7d02be0404688923f0409054e5008a1d09c6177452c8f5d0676292a0a0c47b0ac20faa09fc1c9031a04fc2208a4e827f07240c68a54826b098c1af86d510a23eac2de8525025e43ec89c916902e20bac17281190186003c0c98f17065504060be8bcb214e0452060c3fd1515015601d919b04120ea4080830b1649010601780210082098c30f83a100aa1b6c09a8851025e110c16c82e507622aa202ac04100160e8430f82630a2e00840178055028204bc1d789b101822a5c3e38769027e39bc7c48dc902ce47447d98a3a827f002c0a08439027e13440b384d903aa434c83e413f881e08846af813f18e105065cf8bf280ff27dc119405580820e8430f8263005e06d41d789b1019200c402a8a5121ce063202ac17902fa330c679840f02ce32c40af8a3a80a31f143de85550f6a075a020c423004200bc0a080550082054c03f86db00a243ec89c8171025e03042b88b9f16ea2e8c22c8b6280ff054c2118517004200bc5d4807e82a700bc0c381b50db601461d782f714022aa2020c0550282108c28b802f00a242f4061840f2272027404f800d02ce03bc0a980410db60174612863d1871010628b80c3013e054c89c923f217a01020a9c0cb138214cc27185e0827f047c6d940ef887220c40b0810502423b2c14a85891515014602a81410846008401790bd081e280407786db02a6) (ReplayFast.packedGroup 6 0xf1c16a8459009604a408f90ff000a017c0b391071f3e0b9c908405f996a2d5465c404b878603346594049878618a40208d188057009c0d380df00520fdc1db840f00be00ec87d908921ce055c08581290056108c0658f1b0a32047c3df87c10f8e330458e8b190f3e01dc39b87690a6a0f1c87f8001035e06a4068804b00920be41b88724805700ac68a410b87ee32b465281ad193d017e207800b00520fdc0858129024a032c78d8519023e1efc3e287c100ea1e7c3db8737078e43fc00084590cc60014025805f0342071466941a186be14f465a8ccd13ca076c6398cd50d72335c30781a0824b34541138cd080bf049429e805e824b0aec65a8ccd13ca057c0b3840507fa47f4520410b995e32b40928ca081bf069c01383f7008e037c2078af7038e042c01d8d8321ce14744158d2c838f011c1fb8af7005204a486f801d13ba182c28a851d13ee071c6ec410b805e34fc5688d8081bf069c013804707ee2bdc20780df0076439c085812921be00746ea86191bb1042e02383f715ee002c1af8d7f1ae2043c0858d8081bf011c1fb8af700520794094921721be277439a85150f3e0f1c22c84051baa037c6ca41e5808e0fdc57b8d7f01be34fa0e3c4d102ce439c007814f212205cc275851512fd069e0d381c7005e103c005851f03a207641588ca919d604a40af8d0b03af14740f480e8838f069c1af80270996071c28f800b03ae07547d381d901ba16fc72d91c9029a06440f5822919d507660e88d0883af10ec21a8d08838f103c1fb842503a2002c6838ca90c1e4634113812902a61efc3e08ccd041214cc03a8737211200448b18157054e001407b41a7804e0fdc00581a7005e103c0e3851f03a235d486f81d71b91071e207851f03a2071c0ebc2b109960aca0e3c00b07ee071c09490df169600720e3c00b1a5235dc28e882a834f009c0e3800b06be132c1fb840f0a3e075c21d80dd03c63e9c2df814d1cb647240c881d9034e35ca0ecc00b03b208a46ab41d980160fdc09490df003a18646e541918a3e132c802871f0322093a0ebc00b07ee07447588d7501be437c70690bf1b91071e087802907ee071c21387350e7e1efc55341c7881e002c01483f70f3e0f1c22c81d10a3e35cc20281a7a1be371a0d0c6db0e31063e24681a4821f16b4307842507ee46343e285551cb21ef476f8227008e06dc00e829b0f763fcc08782ff048e09143c1418180163ab470681258a7a032a085c573086e189c1fe81251686079434b8a0900c9037e21383f70a7a1dd441c879d0f423b7c3e09188814f43fc2314043844e029a013c0270086316401e800b21b6316a021c02721b2002c71980df1ed6436401380df0416336c213802f1c72074487882350086112c3de912f1dbe06047f940dfa1b2009c105802721b2037c085413d82ae05c417b81ae8217009c86c820b02162bc46ef410b821638e45cb835f027a182c097823e827b042c71c81371c6e336c0238e3b060e16d41208f948217336c0238e3b062616b4085824f0db208ea085c5c519b6011c11c40df9c76109482c8e3701d6010c309820e804f009c86c80df018648fc89c84d31891037e01390d901be00bc63d810b189243ec1148c66821700bc1138c7a81bf009c86c8c7d01be042c63d8629008231fa085cc0f18f204060be836e81bf4364013800b03a231d206ac22701bd01562da821a800f3b7c6188195000e042a013c35f004e00bc08090d902a204f400580d519ee030c91f913900a903566b1804717aa03546db814d1d0e0764572414d83c6037428f85bf1cb6101206ac427023e0354743413d807245a400582291cb90406013835f04260404017898119fa15cc2078d69027a076c6de413da1be047c1f7903882030d7c0138213081e04040ed8981194e32ec08f818e82030d7c013821303b60404050c17101410406207813d1b52349c0af81d11b7604046e0413d881e15cc3138437027a0fbc5a181d103ca01943948fcf0d2e167c2ab822704b504f6313840f027a089c86f8d38818306847ae89a2804f009c06180c121b244e491f800b00ab015472e40c1804e00ce061913908720704060402786be009c86c8033001633da019c00b1d162f540a68e89081e358c0d383ef247218a47468dfb025e147430980411cba147c0498032834f04a40128a8c829b002c7458047084e183c5728e8701aa36dc0b39089044e37ea06ac17f1ac604a40bb90dd1f720564067873f0e86116403a87591f6a472407b8145034e0cbc72e4055844a37ea013c35f107e0354207802717ca33fc74e8d6b008e04a40e886291d3204bc28c824b1cc9009e207802702ce06f4844805519fa329c7cf81291e2e2d0483c825880ab06f40a681290f861d0c76f8fb50f7a071c0be85190352057c07481bd1d3e18a45f3812f00a9071e74b862900823a6a0a6c0471ace35b43098ae4819b18a40204027881e07440e38027019a329a013c4251fe61cfc3a0874300ea1d6439b87e3004e053490b923b03ad009e01381ff04b737fc6c7811f1a7107fe02383fd029a04a403681f503ae18a48ec812f0252011c0ff8519023e181c0af8da883ff36ec06d80bc83af36f43538e96829b359c6938b211ad90436314809481ab20fc0868cff0c1e05340b381bd19f6103c28c8a97194e1f1c094876921ce0ff426c8b27001e))) (q (q (ReplayFast.packedGroup 6 0x15c2054c0a7003a098c1fb802f015202e401d908921ce05b402480cb05c6030422681290f8e1da409e40cb9abe02f44c78db2818336040d68d308173029c00e802f0442087c6fb40a9973e029c00e83f7004200bc305861f017200ec84490e70aa626fc2ed8b130d92138c01b818f015102e600e861f006e0074053861f005e08ac71140af80c210e45cf81fd08aa095a054cec3035a3772053c01d00520fdc212861702a63afc29984591646029c00e826315e2029c00e82df03e501e622d8078814f007421283f7142a1f142aa861701dd029630f8eb4813701c405e409180520fdc213809122a606dc3de826523e10246134827316ae3f2203cc079030a1e2c2f885ef0d4614843d840798d021a0c2f94043844e312a019c1d10121002600e800b0012059c844803300f231a2019c02b00120d7c0ed802b0012059c844801d004e0f0c0198c4701121b82019c03302ce42241e1808903a2010c1188c5318120404627408982ce42242688f9f029e424473b8387064a068c31d864522ae16c47d7406f87fa0fac2b78e5b02061942019c0c308720702004c02b003a009c1db835f001200bc019806f186a04b405e8067084e103c1548c2080df00bc005806f005e022404d8c3d180e30fc8788045057a310a04dc089031a026c21381770182103c114802f076e2c1c6498c2b0636413c4c685ab028d026e0178229182d00ce004801d005602240058033032231a2019c02f0112002c0c8806e8013009c00e802b0112002c01981d118723044643800918d100ce0198ae915da30d40968c71017a013c2078c20806702240198c41187a301c0be8c4306aa03a2019c089081e00ca048cc05182e470460a403382b604640488c19192a00cc64e81770ec20452048c15b0122026c0258c97161a2c44027404b82b6012a04dcc29014a30ba048cc05182a306c28c89f2811348fc0b5800b011201e40618f0b247e05ac21c80611062058419182d7058204140cb4089a47e05ac005905900f30894625400982b60c6c0bb800880df08a464240098b6a090c1a9873f0eb21dcc004814480970e740c34043844a3142019cc191dae3252015c01d008643ec6228033003a010c0158c3302ce13448b486d5227239e4864800f001a03240a7800b0162124462d8a8b00de2c3a021c08d003a00ac6198167211203f2019c22718c100ae09d801d15ce2b8c013802b1e16307c01983ef01121abc62f84230a321d7c23d8a8b1ef2302c0278c62806700740158f0b183e00cc4c78c5e8067007400581d118b500ae00e813b004e07bc064800b005e316c631802b07de1abc1248c5e805700740058c5b004e07bc01780c9081e307c4c7807118bd0076015802700520fdc1e18033016e010c03c80c9013608d40a98ebf0892198c29e87bd0f823b7c39b8f0b0096011c14d81b7003a3fcc3dd81e105fe07ec3b5876d13423d5c31880a680970f0c03c83f7013608d422487c70ed2054c29e80b70122012c65185190171012e8448cc6808700ac0758027006602dc005802907ee0f0c1af84cb01923c2c05486190a3e012c21d8fa7029a064466e81c9173a2e640218448815304445028d4e80970744025409b81523942025c0b70016390c66e810f1c8900ce015802700520fdc1e1802f013600cc07580410c163afc0a984590a662c8c0c1804b0056009c04d80c91e160fdc014802f00660f0c07580410c163afc22c81530a662c8c00580ad07fa0672037c3ed0b060f9a025c02b005e026c019800b004e00a41fb83c3076e03ac020860b08923afc0a987c50f7a116429987b7164601bc7208b991c8a072c36d82f700961c6c1618d9c80df009c1fb8029005600bc04d8033078603ac020860b1d7e11640a9853316460ebc0468439081e01bc8448a1f0402075426891ad0d9e0b24079406f881e026c017843900de00ac01383c301d601042a58b9f07ee00a4019860b1d7e11640a9853316460ebc22487c70ed21ef41db835f02ce3b1c1fe84850b0215bc0fb86cf015e177c28a85ab019605548d08da48197353405cc1290279026e005802b004e0fdc04d80c91e1644e4787808d03a2024c66e8d491bc20b2486f815f055636740b3897c813700bc1af801e8097198c3da8425154a038c291804a80f3109c21180d2806710942118e528057009c01483f706be00ac061923f22723c2c0198079005e027404f800d02ae059c005801f0fd204743a587bf0f8e1e7c3b483c90a6647cc05c816102e60c8c08282d703520b0409481971aad01e6013802b0066030c785913907ee032c005811d00f2019c7598eab1ae6057c1ce90451e3501e6005811d01863c2c89c923f07ee03340c0854d00f2094c23a862702e604140068293013607d40ab8a870252034469d40cd80520fdc212860f019a3afc26881670a4e1164007910a81bf1a2c31c86430d0e157c2d040cd80160fdc1db8425019a46342d68e0923663642065c033018644e491f83f705c210f40e08f5d0a3e032c14380d18eea1e843e08b3f1375033611382868197002c7078d91135637ba02fc15f0229012e4c781d309f9012601780708057009c1fb81a701be00ac2078049007643ec84490e702ae042c094804b1e36146408f87c719721da44f88cc4809700bc68b80bd03ae3462024c40f00520fdc0248f1b0f7e1f0403a879f0e6e) (ReplayFast.packedGroup 6 0x13e6fb8e75081e350a024c17d06a50026000802b009205f40048235084e146422587c70ed200c417b900d03550126004802b044e088c6f240458bda050428040438996147c7d38466801300ac0044033a2023912004c2230026000407a80012202002c0008031001100ae00080c71cce0002013d1011c3100767948000801300646f0822f1bdd000600080270446002486c8001004e002c10f8dfb21f6088472e4009803a00240008c7b02d20074004806f18a1007610a80090002009c00e90fb020d00760008027043e3122004c83f00660024000802704c62bc2004c001004e002482c8043003a001c01589cc801300cc0008027005e422402280091d3243ec0b38048808b0084019804f0002009c0228001004e10948448439173e3b1c1fe85610ade2a2c5f5847b0916121440387e321f605b40b381f7056e11bc34b8139097a145411080bd09fa36a2027c001004e10940228060801300bc0518001001100ce0008027009e0394000806f199600bc70180270c2e16d45ac856100660ff4812406f8002087c013404f8002009c0728001004e00bc82c8a7d1d8e0ff42b08a8b08f6011410f8e031bfe2fac28c88070fc613f41108d8f1bda059c26886d51015012673281491b7d0116017810880873dac74e4033821229f46658dff1c06381428b81f0805702041318e9702aa021a00ec26301023a5c28b80868013416467f40018002088c004400180660024005801d0002012464c8c850056324c00380448013002400e806f0016013c87d8042809f013c050800880df013c004801d0092002c0508c84809f002400e80010092326487d822718a501160b18ae480570074015403f801a149a019c0490066098c05b801d01fd00ce00e8049001244e487d89771812089c60b401d803a0244024801d04c602dc00581ef0066187401f804503363414785803b0a4e0662022c0b707ee0ff44dc862b21e215cc7bc8045049a00a41fb844d230e26d43e08533092e1cdc83885a4807f00740198263009207bc05b800b03a23c3c0cd4033803a098c02481ef016e002c1fb800103d6346c7cc8d151e361f0439b80331e1600ec6578527023e0812019c18b19a5001e131860b0c3e021a000c0010446001a000c049000e098c05b8001182e00cc52d8c9280670004015c04900160744642400780120d7c000800b0056013c87d916902e2103c007800d000e3c5c73b831f064200cc5a0819320f20bac09087ab00de010a019c04f001243ec003800b06be00040de8042800f0024207817121f6013c2d6802b000210942f183b7006601c401f818d00f21efc3de88030f3e1e2c25f912b00fe46840038c430a7a2eec3a685d080ff00041e18c3d00fe30a464b81770a7a05640c385d10dee287203cc03f009e183c00080e9134900fe00490fb009e002c000842500f2312c8e4845919122eec7c9803e80f301c40049169001a45ca038c00921f6013c307800b000210942f183b714ba089c3de8195189607446274033881e00ac0058001084a01241db8c110066301a027c02b001600240008049190a305c87d916902e23144007804f187e3c5c73b8173063202a2027c0490002103c6158c1716022c1402781d1192500ae004802b00d7030c89c40018092007413181ef016a0074131804903de3c3c00e8263009207bc05b8001045a16b41fb8a150f7a002c16f83b7033632d40e88aa519a100061fb8a150f8e1da43e0873704c602dc00582df1a0e3c2c6578129000207440fc8d1519a6146409e903a809300bc024806b046601ac024800b00f2026c4db8c4b00e201ac024800b00f22be40108629025d026e03c804900d6002c57c802f2356008461c85252272309409786290192322400f851d13e6320a03cc00900d6002c024822118d101c610f802a80d701c403580790176059400680a7013d01e6035807122720434064406b801201ac0178049044231c2038c06b009200bc03884391616008403c8c410176059400784d11cf239dc0ea8321026101e60358049005e01c42928c2d08722c2c0108171015e3f04305878d192901c60048263030600bc024806b18e20024620814900e23252035c079227245a4006806b0136029e73c90c90922029c06440a98b6a090c1a981b30c95029e36a916f0c523ebc2e3409b80f2026c03c913900d6098c064409b821a00aa035c07922d2008c2128021015e182c04d8e7921921164248806b1d7d026e03c9139018600ac0108439173e43ec0b88525084a01241db85b5043e30c460e904f1f82313a03cc00904c601e40648f0f014d01e60048263030600242128049076e02a4844816d013616d403c8221209e308203cc0790011026e004802f0442026a054c009014f0124110821f188d0186243843500c2143c1f683ef17e101e61108c34809300bc1fb801d0016012403c80a70a4a43ec16a8d751c1a1e9c09481f913e9029e03c8049003a002c01782211cdd01e6024801d084a185c0a9853307ee00a475f8459164628543e285550cc61efc00585c5076e029c0dd908902da08845db8d57046e01e2053c00b04c6035a024c01d04c6012405380c92271029e024801d04c6032413183f707fa02b2024c0a7003a0fdc010802f0152012429290fb05aa1e9c3d082550f8202bc3058449084611940628e1a815f05c436a85e1015e)) (q (ReplayFast.packedGroup 6 0x41403480a30252189c8788573002a01940068063011a02640c682d3039a45a409c813b13c501f68b480e080ef10c41db85af00ee01f4878800d22d2047203ed04f010501de0ed81672112089c033406f803201bc06580b907e610b401483b702fa2f2c4f4873f0e8214ec29a879f0f5a0f1c88a807703a501be00c83f300de437c90b808d0e6a059c3cf90890eea013a037c3f300520a0a00cc06f00320402037c019028201bc086810900fa044e0f180dd0b7e043e72d91c9023901f6074817d00fa1d6408781672112089c02240198032014c077822301c5014e063882f2272022c028401980a6006206fc0cf02b245c200cc01901e6037c10f80fe81bf03cc87d822101c1016611780e0803304fc01880f500320382029c053018e20bc89c808b01fd014e02980c7105e44e402bc11301c1014e0a0882f0c4e084406f821104c60d7c02984cb0a3e00c40f1916900ae03742df81dd02dd014e20482110c4e20bc131835f0146014c01880c722d2288402c80e1039e06341288293070602643008987131626444c4857b05560ab4147899280a714f4033804f009200c40638053214245a451086ef0e86038404881231f6a0e743d940578876102431385a30b5215d434c869700ae094437281750c0905060a090d7008a089c0804019845e00640254141a1ae040409fd0fb023904f626881d482770c6c0704135844e00da098c23101c1047611480e0822703ec11880368157044c055409982ee047200dc2090c52154c1d4919b16763eec00d80991ea60982097cedb015504b610f804e802b3e6400a408993f60222095cb730299049e5ad812e80cb189c032412582ce038408f81348243059c090831921ce003c73b4121886616d412181b30c9602aa08fc2c90cea19ec8e2411d82fa023208cc28b06d1022e11280e080030004045411780023fa2089c00103bd044600082b8821f00048d1410d80022bea085c0011d7504260008afc820f00045fc40e180020382082c00117e9040e0008b2c8203000464640ff8002384a07ec0011d6d03ee0008d7a81e7000472540ef800238d2075c0011c9903a60008c8a81cb000463b40e380023a4206cc0011d1d035e0008e9481a7000467c40d180023592066c00117b1032e0008d78818b00046be40c18002309a05dc00116a102e60008b4c816b00046a540af80023a4a056c0011d7102a60008c8e814f000472440a5800236e2050c0011a55027e0008cbe813700046e7409380023742048c0011b2502360008dcc810f00046e94085800230ea041c0011b8502060008d9e80ff0004753407980023a8a038c0011add01be0008c8080cf00047034061800238fa02ec0011d51016e0008c5c80a300046fe404f80023842025c0011bc501260008e16808b00046264037800234f201ac0011c2900ce0008b8280570004655402780023432010c001199d00760008d028027000460940118002343a005c0011a2500260008cde800f10d426581d48003000400380850025001e000801d04c600240088007005e00c48b4800b19e60e640ec81191a2e012468f83af0c3e112c3e387691f12330c0b384d123a2422407d8cb1024e335200ec001238600240088007005e000485e8ce4801300040098031081210948b48009003a08dc1108051006d007600480010026440401891690405002600080132202021400890bd049a00c48b4805b08121094670808d01d6184c07486db001205e465b8167211207b2009c0012386004400090bd001633740189169044233aa008c013000e154c000820d0812179401780a3003a097401a802101ea439c1d780d900223eec08b89990c76024c19486e7031a0e4200ec0010026001c10385530c5247cc14e81b9000e154c7dd800101b200d401784091dc9004e009803300560114013801d000e182c020802f000200c48b48049075e0bdc01b8e231d8605f40a58ddd23a213440b3812b1b11009e00e80070026182c0228041004d011601580330026002c003802f000244040528e448067004c3098617004f00ac0754013804e004c2138033008a012422587bd1dbe2a8c000803122d2020a024c007005e0b8a022c033004e004c003802f0002386c01891690a3205f454b8fd1009d00ce01380130056109c003802f0002394c28c817d006245a4225808d0f8e1da4075811502b6057c6d291d11aa1009e009802b0016001c01780010066440428f8093056205fc737805d05920e6475a83af004d00ce003800b005e00cc0004013808a087c00940458026296c000803122d2080c000802b006245a400591011bde01140c18d90808b0004880800b0096383a009c02b002600040189169047d009e28e8a70802700ac00580011bc244040158de515be01246f240098f8a1ef42aa87b524420112003c00721f6002403382210025001e0048001003a001c144821f0025001e030800100264404003821f001200040098027159a2a5a030c0090026002c10f8e0a802700040098219001200ac67184270016390c8808e510a3205f486b8e5702260d5422540518002184c0284013803a0024009800100163a2488080851d2e33f452d813e8027002400e8001006238e4063840102a1002611180090056004a004c223005600240308001006200ac00c4061803a000414b8219198d002600080f50011) (q (ReplayFast.packedGroup 6 0x1b54099400983aa02c40a7400380260044004840f1f0e000a004c009002a087c010401580362bc2009c0150042004c0b69088802b0064009d0d90005002e11b8092800f43ec10f8044800b00140098225008a088491f805a800b089400291e30035001685e805e8007000401581bb004e001c001815702be05640708029044e00440da8f9f0daa44e40208119024d000e000802b0376006c0098027025200740b3800301c2049408f82ab239e04e41878a25073a002a001c1670056006c0098027025200b401280111f3e39e48648f1708b214540b981a90ec61d9403a8737002a000c00281c300d90096113802a803b0004015801b0026009c094802d005200743ad8edd0e9e1d848c880db08b203848e4802502f206a428d800a803b009c01586a7004a00740708031005a006c00991c908b20f348c840318a6614f4008916f036900763538025019e006c0098129005a0edc06d87510f46074400e83f3009a0f240a181bf00e500ae010801b0026009c094802d076e43ec01d90bf01c200a40af80cf0056074400e83f3009a067c39a80750f3e1c8407b81b1054e00b44ed402b804e00a406780e102be006c0098129004a1a9c3ad8edd0e9e1d8407b833f0f6500060188051005643ec070923f000100c6018821f01dd00c6045806b0055001e00381028057001c0694029800e027a013c0070055009600380268043001c010401d800e0072009c0070025004600380108017001c0054009800e002200dc00701ea038485e82210011005e36d842f0a3618f200ac02500e1001e019801b000e029c00d8007217a005c113804f007643ec05e840f21ce001c00a801b01d2023401880ca800f005c0038029044e012a014d0fb0051001e00b813f0086436485e80070a3e05fc01b804500a200b41f98a4921be11642028090806305740678129031200e439f80750eb203dc19780de800f001c018403982ee298c0c44031802e089c09f8066800f147c01c8435090e093c003806f0349005601c80eb002a006c01c81d10159005600d801700724364056807f002a05fc0628031018e0194054403180723c3c89c808b0069006e207801b01ea00a602380e08037005c00d83b7006210c401c8029015216b40be904f010a059c84480450072048405440298062005c01c802917961cfc3ac86a70126059c84480608053005c2d6803100360edc21881291796413c39f87430f3e3ed401480e121f600f41138048807b2f2c3a28555007a005a014c17d0062006c00b815f022a06a428a808702ce101484484591776012200dc02921b20054077801b01ad00a601490d900a60392014c031004a005c1418bcb07de1cfc8608028808f08a400b4043844e005a018c03121b20342018c031002e0edc0608047026a005c01c80c50b5a42240b38727014100c60188017016a03d402c40318062005c2e29169105e015a01ec60d00a900ce11180168037023c11e8032802f005c00d80a3007a06d4045403d8116028c131835f0c5200f2020c6d51cf2361478b846f0a3e2d04163403da2d2003c0b886d5024e02547d782eb05ca190c78b80430325006e01c8017021606cc12185b50082018c39f8773044a08740708319081e45a40b880fb001e003401e8e7701c6006c04d40638082040401c905702150106018807d044a005a00dc101019e056486f89bd07de085c25c80fc802f005c00d90fb01c200e408584330076090c20790e701f6026c18d8177025e037a00dd0891e1e00e4051840f008201a400d4041808220bc01d90fb01c2439c031807984420202031c40f21f620bc070806300ef088405a4063a1f620bc070908902ae033c0bb8039063605143ae874300c608840754063814610cc0554041a1f6038401d90e7081e42240ab80c1010a033c0bb8039015210cc04281170486273a019c6150e861f8c3a2855508661b6c28d817d24423c7a00bc0410072039c07f803302fe147c09b803700ce018c85e804520c618a400b80510bb60fcc83390df02ce0242031c51f0562038402fc2210095010607f804f007200d4051817d0082012c047873f0e861d647da805f081e00da02fc6a70122018c070805f009101060278039006a42f4022840f179600dc0248745004a0a0c2aa83ef21820102038c12901d901be26a86ad03a9018e0b2811b01e1006e00d80c880830104305805480c3089c01a4015802a02ba01cd0d90029006601c916902610056207802f002a038c00a80190c7e033408940198032005406840198032005406c8bcb0e7e00a63ac86a7014a059c844822700a1005600a8019005203ec7cc8069042e041c86f812b013500a600c8015005203ea01fc22501fd00a607e8aab005201a45e582830e7e085c1f987590d4e026c01f81db01e500560308015012e02ec089406180c6005400c8f9900de088c030406f89e2178c032c3f3085a00a409492171ce61cd4399817b0f3e3b7c3d483c9078e3b8c88a879b0a6a079a031c01503c616fc06e826306be189c28f8285021d0056111801480bb087c033403f84c6028c03480c9007e27b404e403f80ba04a40be8bcb214e2f3a00ac06f06be006401f8071019602d421880150e7e2f2a00ac0bb076e00543ff80a0807f01bc1af801900c6029c030804700d2028c06490a10e7e1d6435390f1007e0202031c07700f2) (ReplayFast.packedGroup 4 0x8003001240cc00240038446000c86c80068007000400140098006038a002c0050221000e0018005016d001e07780058006030c78780010006030c89c80e101aa00fa000c00b000a00040018f0b02da030c844800e800b00040018007247e01dc0008003000e002491f807900060004003923f065a0014094800d05ee01ea006c0010006001c91f842b005e007c11080a6800f00040178009000e000c00f800d002200bc11280350092005c0274011844a0242007c22500950036112803680170884000400980020cb40448001065a060a003c22501cd0006831800d0b7a191431d86490c8e190400184cf0d9207dc170802f01c201ac29280f922d244e487d817110a247d40078023001202cc27584ed0b1a129422c8001016a016c05387570101000629980030002149421c80070022002c1f9805c801700041e5879d1dba04b409486a7001627aa008c21f006d003600180e10a4a45a489c90fb02e21b54007800d082610548ab8009026500360709169001a003c001806b0daa05c487d8b5b0a4a004409e91c51cee0c7c2dd80e10daa00541b4867b00260b1a00ac3b100270b6472d401181c21b5400891ad00260d9c1b2867b060a0b1a009d13f06560e1c05f401181c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33088 : (runProg 6 (evenMask 217) (s33088,get4 s33088 0) p33088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h70 h80 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u101 (R u70 Z1940 70) 101) 110)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s33088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5001,Z1018,Z1018⟩,⟨(R u116 Z1854 116),(R Z6686 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2854,Z7528,Z2854,Z2854⟩⟩,⟨⟨Z181,Z4148,Z181,Z181⟩,⟨Z1236,Z5656,Z1236,Z1236⟩,⟨(R Z2195 u44 44),(R Z6848 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7730,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z506,Z4504,Z506,Z506⟩,⟨(R u27 Z1403 27),Z6017,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R Z7136 u128 128),Z2407,Z2407⟩,Z3273⟩,⟨⟨Z739,(R Z4758 u8 8),Z739,Z739⟩,⟨(R u91 Z1585 91),(R Z6370 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2678 116),Z7285,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3569⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5105,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u37 Z1959 37),Z6753,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2881 u52 52),(R Z7565 u128 128),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),Z4232,(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5736,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),Z7039,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3116 57),(R Z7768 u128 128),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4568,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z6122,Z1483,Z1483⟩,⟨(R u57 Z2490 57),Z7174,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3319⟩,⟨⟨(R u16 Z789 16),(R Z4829 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1626 16),(R Z6462 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u116 Z2695 116),Z7338,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3976 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1162 21),Z5154,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2019,Z6777,Z2019,Z2019⟩,⟨(R u121 Z2935 121),Z7655,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u70 Z380 70),Z4304,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1354,Z5785,Z1354,Z1354⟩,⟨(R u37 Z2287 37),Z7065,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3180,(R Z7847 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z634,Z4636,Z634,Z634⟩,⟨Z1512,Z6186,Z1512,Z1512⟩,⟨(R Z2562 u52 52),Z7212,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3385⟩,⟨⟨Z892,(R Z4885 u8 8),Z892,Z892⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6504 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7361 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1200 u85 85),Z5529,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6826,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2953 57),Z7692,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z465,Z4428,Z465,Z465⟩,⟨(R u91 Z1387 91),Z5976,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2368 110),Z7113,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3233⟩,⟨⟨(R u70 Z702 70),Z4700,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1548 u86 86),Z6250,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2594,(R Z7247 u128 128),Z2594,Z2594⟩,Z3469⟩,⟨⟨(R u27 Z941 27),Z4920,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z6560,Z1787,Z1787⟩,⟨(R (R Z2805 u86 86) u102 102),Z7503,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1028 116),Z5017,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6734,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2858,Z7534,Z2858,Z2858⟩⟩,⟨⟨Z187,Z4176,Z187,Z187⟩,⟨Z1246,Z5704,Z1246,Z1246⟩,⟨(R u108 Z2203 108),(R Z6855 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7738,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z510,Z4520,Z510,Z510⟩,⟨(R u91 Z1423 91),Z6022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z7143,Z2418,Z2418⟩,Z3277⟩,⟨⟨Z770,(R Z4770 u8 8),Z770,Z770⟩,⟨(R u91 Z1592 91),Z6449,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2683 116),(R Z7292 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5118,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u37 Z1969 37),Z6759,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2898 116),(R Z7635 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4252,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1319,Z5749,Z1319,Z1319⟩,⟨(R u108 Z2264 108),Z7044,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3137 121),(R (R Z7775 u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4584,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1498 u85 85),Z6134,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z7179,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3327⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4839 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1653 u80 80),Z6488,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2699 116),Z7343,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4000 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1173,Z5235,Z1173,Z1173⟩,⟨(R (R Z2034 u8 8) u38 38),Z6796,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),(R Z7662 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4376,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1358,Z5829,Z1358,Z1358⟩,⟨(R u37 Z2296 37),Z7084,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u110 Z3192 110)⟩,⟨⟨(R Z642 u5 5),Z4652,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u22 Z1517 22),Z6196,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u116 Z2568 116),Z7229,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3403⟩,⟨⟨(R u22 Z901 22),(R Z4900 u8 8),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1735 u38 38),Z6526,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,Z7368,Z2764,Z2764⟩,Z3707⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨(R u22 Z1205 22),Z5583,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u108 Z2145 108),Z6830,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2973 121),(R Z7697 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z478,Z4448,Z478,Z478⟩,⟨(R u91 Z1391 91),Z5985,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7118,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u110 Z707 110),Z4716,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1552 u86 86),Z6282,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2618 u52 52),Z7254,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3475⟩,⟨⟨(R u91 Z967 91),Z4966,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,(R Z6570 u104 104),Z1814,Z1814⟩,⟨Z2821,Z7510,Z2821,Z2821⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),Z5053,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1894 101),Z6739,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2863,(R Z7541 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z191,Z4192,Z191,Z191⟩,⟨(R Z1251 u86 86),Z5713,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2250 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3074 u52 52),(R Z7745 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4536,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),(R Z6027 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R Z7150 u104 104),Z2432,Z2432⟩,Z3281⟩,⟨⟨(R Z774 u80 80),(R Z4778 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1603,Z6453,Z1603,Z1603⟩,⟨(R u116 Z2687 116),Z7311,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 Z1113 22),Z5127,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1973 37),Z6765,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2921 57),(R Z7642 u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z335,Z4272,Z335,Z335⟩,⟨Z1329,Z5760,Z1329,Z1329⟩,⟨(R u108 Z2268 108),Z7051,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),Z7794,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4600,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u22 Z1502 22),Z6158,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2537,Z7186,Z2537,Z2537⟩,Z3341⟩,⟨⟨Z830,(R Z4855 u8 8),Z830,Z830⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6492 u128 128),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u37 Z2712 37),Z7350,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,Z5264,Z1183,Z1183⟩,⟨(R u57 Z2070 57),Z6803,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2945 121),Z7679,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z429,Z4396,Z429,Z429⟩,⟨(R u91 Z1378 91),Z5870,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7090,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3202⟩,⟨⟨(R Z668 u69 69),Z4668,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1529,(R Z6204 u104 104),Z1529,Z1529⟩,⟨(R u116 Z2579 116),Z7236,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3417⟩,⟨⟨Z929,Z4907,Z929,Z929⟩,⟨(R Z1760 u102 102),(R Z6532 u128 128),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2774 u38 38),(R Z7375 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4112,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1212 22),Z5601,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6837,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2977 121),(R Z7704 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z484,Z4464,Z484,Z484⟩,⟨(R u27 Z1395 27),Z5990,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z7125,Z2382,Z2382⟩,Z3265⟩,⟨⟨(R u110 (R u70 Z717 70) 110),Z4732,(R u110 (R u70 Z717 70) 110),(R u110 (R u70 Z717 70) 110)⟩,⟨(R u27 Z1559 27),(R Z6290 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2624 116),Z7260,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3515⟩,⟨⟨(R u91 Z982 91),Z4980,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1819,Z6592,Z1819,Z1819⟩,⟨Z2830,(R Z7514 u104 104),Z2830,Z2830⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z5067,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u101 Z1899 101),Z6746,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2873,Z7558,Z2873,Z2873⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u86 86),Z4212,(R (R u70 (R Z294 u69 69) 70) u86 86),(R (R u70 (R Z294 u69 69) 70) u86 86)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5728,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),Z6881,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7761,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z546 91),Z4552,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z6105,Z1447,Z1447⟩,⟨(R u16 Z2444 16),(R Z7166 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3285⟩,⟨⟨(R u16 Z781 16),(R Z4816 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1620 16),Z6457,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u116 Z2691 116),Z7332,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1154,Z5142,Z1154,Z1154⟩,⟨(R u101 Z1997 101),Z6770,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),Z7649,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4288,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1350,Z5772,Z1350,Z1350⟩,⟨(R u108 Z2272 108),Z7057,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3158,(R Z7810 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),Z4616,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u22 Z1508 22),Z6170,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2551,Z7205,Z2551,Z2551⟩,Z3355⟩,⟨⟨(R u65 Z866 65),(R Z4864 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6498,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R Z7354 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4044 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u85 85),Z5312,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z6819,Z2117,Z2117⟩,⟨(R u57 Z2949 57),(R Z7686 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z455,Z4412,Z455,Z455⟩,⟨(R u91 Z1382 91),Z5960,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z7107,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211⟩,⟨⟨(R u16 Z672 16),Z4684,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1539,(R Z6230 u128 128),Z1539,Z1539⟩,⟨(R u116 Z2583 116),(R Z7240 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3443⟩,⟨⟨Z933,Z4911,Z933,Z933⟩,⟨Z1765,(R Z6540 u104 104),Z1765,Z1765⟩,⟨(R Z2800 u102 102),(R Z7391 u128 128),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3721⟩⟩,⟨⟨⟨Z174,Z4124,Z174,Z174⟩,⟨Z1232,Z5607,Z1232,Z1232⟩,⟨(R u110 Z2161 110),Z6843,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2981 121),(R (R Z7711 u104 104) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z498,Z4480,Z498,Z498⟩,⟨(R u27 Z1399 27),Z5996,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z7129 u104 104),Z2401,Z2401⟩,Z3269⟩,⟨⟨(R u16 Z728 16),(R Z4739 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1570 27),Z6362,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),(R Z7267 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3540⟩,⟨⟨Z1001,Z4988,Z1001,Z1001⟩,⟨(R u108 Z1846 108),(R Z6620 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2841,(R Z7521 u128 128),Z2841,Z2841⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1022 116),Z5003,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6688 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2855,Z7529,Z2855,Z2855⟩⟩,⟨⟨Z184,Z4156,Z184,Z184⟩,⟨Z1237,Z5659,Z1237,Z1237⟩,⟨(R u108 Z2197 108),Z6851,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7731 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z507,Z4508,Z507,Z507⟩,⟨(R u27 Z1404 27),Z6018,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2408,(R Z7137 u104 104),Z2408,Z2408⟩,Z3274⟩,⟨⟨Z764,(R Z4759 u8 8),Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z6372 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2679 116),(R Z7286 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u22 (R u21 Z1099 21) 22),Z5115,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u37 Z1960 37),Z6754,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u116 Z2886 116),(R Z7566 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),Z7041,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),(R Z7771 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R Z1494 u85 85),Z6126,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2493 57),Z7176,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3321⟩,⟨⟨(R u16 Z793 16),(R Z4831 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,(R Z6464 u104 104),Z1628,Z1628⟩,⟨(R u116 Z2696 116),Z7340,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1164 21),Z5156,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2028,(R Z6778 u128 128),Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z7657,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u70 Z382 70),Z4308,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1355,Z5787,Z1355,Z1355⟩,⟨(R u37 Z2290 37),Z7066,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3182 u46 46),(R Z7848 u128 128),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z637,Z4640,Z637,Z637⟩,⟨Z1513,Z6187,Z1513,Z1513⟩,⟨(R Z2563 u52 52),Z7213,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3386⟩,⟨⟨(R u22 Z894 22),(R Z4886 u8 8),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,⟨(R Z2748 u85 85),(R Z7362 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5532,Z1201,Z1201⟩,⟨(R (R Z2140 u44 44) u46 46),Z6827,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2954 57),Z7694,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z471,Z4432,Z471,Z471⟩,⟨(R u91 Z1388 91),Z5981,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2371 110),Z7115,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3237⟩,⟨⟨(R u110 Z704 110),Z4704,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1549,Z6254,Z1549,Z1549⟩,⟨Z2606,Z7248,Z2606,Z2606⟩,Z3470⟩,⟨⟨(R u27 Z945 27),Z4925,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z6562,Z1788,Z1788⟩,⟨Z2806,(R Z7504 u104 104),Z2806,Z2806⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u116 Z1030 116),Z5020,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1879 37),Z6736,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2859,Z7536,Z2859,Z2859⟩⟩,⟨⟨Z188,Z4180,Z188,Z188⟩,⟨Z1247,Z5708,Z1247,Z1247⟩,⟨(R u108 Z2205 108),(R Z6858 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7739,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z511,Z4524,Z511,Z511⟩,⟨(R u91 Z1424 91),Z6024,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R Z7144 u128 128),Z2427,Z2427⟩,Z3278⟩,⟨⟨(R Z771 u80 80),(R Z4771 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1596 91),Z6450,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2684 116),Z7308,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1106 22),Z5120,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u37 Z1970 37),Z6761,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7638,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4260,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,Z5750,Z1324,Z1324⟩,⟨(R u108 Z2265 108),(R Z7045 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),Z7788,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4588,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1499 u85 85),Z6136,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2525 121),(R Z7180 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3331⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4842 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1654 u128 128),(R Z6489 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2700,Z7344,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R (R Z2035 u8 8) u38 38),Z6797,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R Z7664 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z406,Z4380,Z406,Z406⟩,⟨(R u27 Z1364 27),Z5849,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7085,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3193⟩,⟨⟨(R Z643 u5 5),Z4656,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u22 Z1518 22),Z6198,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u116 Z2570 116),(R Z7230 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3412⟩,⟨⟨Z911,(R Z4902 u8 8),Z911,Z911⟩,⟨Z1736,(R Z6529 u128 128),Z1736,Z1736⟩,⟨(R u22 Z2766 22),(R Z7369 u128 128),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3708⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,⟨Z1206,Z5587,Z1206,Z1206⟩,⟨(R u110 Z2148 110),(R Z6831 u104 104),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2974 121),Z7700,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z480,Z4452,Z480,Z480⟩,⟨(R u91 Z1392 91),Z5986,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z7119,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u70 Z714 70),Z4720,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨(R Z2619 u52 52),Z7255,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3508⟩,⟨⟨(R u91 Z971 91),Z4969,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,(R Z6572 u104 104),Z1815,Z1815⟩,⟨Z2824,(R Z7511 u128 128),Z2824,Z2824⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),Z5061,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1895 101),(R Z6740 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2867,(R Z7543 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z192,Z4200,Z192,Z192⟩,⟨Z1252,Z5714,Z1252,Z1252⟩,⟨(R u108 Z2252 108),Z6875,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7746 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z4540,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),(R Z6028 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R (R Z7151 u104 104) u128 128),Z2434,Z2434⟩,Z3282⟩,⟨⟨(R Z775 u80 80),(R Z4781 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,Z6454,Z1606,Z1606⟩,⟨(R u116 Z2688 116),(R Z7312 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6767,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2923 57),Z7643,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z336,Z4276,Z336,Z336⟩,⟨Z1330,Z5767,Z1330,Z1330⟩,⟨(R u108 Z2269 108),(R Z7052 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3149 121),(R Z7795 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4604,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1504,Z6160,Z1504,Z1504⟩,⟨Z2541,(R Z7187 u128 128),Z2541,Z2541⟩,Z3351⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4857 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6494,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u37 Z2714 37),Z7351,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4028 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨(R u57 Z2076 57),Z6804,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2946,Z7680,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1379 91),Z5871,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z7092,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u110 Z3203 110)⟩,⟨⟨(R Z669 u69 69),Z4672,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1530,Z6222,Z1530,Z1530⟩,⟨(R u116 Z2580 116),(R Z7237 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3427⟩,⟨⟨(R Z930 u86 86),Z4908,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1761 u102 102),Z6534,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2781,(R (R Z7376 u104 104) u128 128),Z2781,Z2781⟩,Z3716⟩⟩,⟨⟨⟨Z165,Z4116,Z165,Z165⟩,⟨(R u22 Z1214 22),Z5602,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u108 Z2157 108),(R Z6838 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2978 121),(R Z7707 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z485,Z4468,Z485,Z485⟩,⟨(R u27 Z1396 27),Z5992,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,Z7126,Z2388,Z2388⟩,Z3266⟩,⟨⟨Z724,(R Z4733 u8 8),Z724,Z724⟩,⟨(R u27 Z1564 27),Z6354,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2626 116),Z7262,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3519⟩,⟨⟨Z985,Z4981,Z985,Z985⟩,⟨Z1822,Z6596,Z1822,Z1822⟩,⟨Z2831,Z7517,Z2831,Z2831⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5069,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u101 Z1901 101),(R Z6747 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2874,Z7559,Z2874,Z2874⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4220,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2257 108),(R Z6882 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3105,(R Z7762 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z548 91),Z4556,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),Z6106,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2445 16),Z7170,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3288⟩,⟨⟨(R u16 Z783 16),(R Z4826 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1621,Z6458,Z1621,Z1621⟩,⟨(R u116 Z2692 116),Z7333,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1156,Z5144,Z1156,Z1156⟩,⟨(R u101 Z1998 101),(R Z6771 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7650,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4292,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1351,Z5773,Z1351,Z1351⟩,⟨(R u108 Z2273 108),Z7058,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3160,(R Z7815 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u22 Z1509 22),Z6177,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2558,Z7206,Z2558,Z2558⟩,Z3359⟩,⟨⟨Z883,(R Z4867 u8 8),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6501 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),Z7357,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u85 85),Z5341,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2126,Z6820,Z2126,Z2126⟩,⟨(R u57 Z2950 57),(R Z7687 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u91 Z1383 91),Z5962,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2358 110),Z7108,(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3219⟩,⟨⟨(R u16 Z674 16),Z4688,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1542,(R Z6232 u128 128),Z1542,Z1542⟩,⟨Z2586,Z7243,Z2586,Z2586⟩,Z3445⟩,⟨⟨(R Z934 u86 86),Z4912,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1773,Z6550,Z1773,Z1773⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7396 u128 128),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3722⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,⟨Z1233,Z5616,Z1233,Z1233⟩,⟨Z2170,Z6845,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7724,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z499,Z4488,Z499,Z499⟩,⟨(R u27 Z1400 27),(R Z5998 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,Z7132,Z2403,Z2403⟩,Z3270⟩,⟨⟨(R u16 Z729 16),(R Z4752 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1571 27),Z6364,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2675 116),(R Z7269 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3563⟩,⟨⟨(R Z1011 u52 52),Z4991,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1847 116),(R (R Z6626 u104 104) u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2843,Z7522,Z2843,Z2843⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1025 116),Z5005,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1859 108),Z6731,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2856,(R Z7530 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z185,Z4164,Z185,Z185⟩,⟨Z1244,Z5671,Z1244,Z1244⟩,⟨(R u108 Z2198 108),Z6853,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7732 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z508,Z4512,Z508,Z508⟩,⟨(R u91 Z1421 91),Z6019,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z7140,Z2414,Z2414⟩,Z3275⟩,⟨⟨Z765,(R Z4762 u8 8),Z765,Z765⟩,⟨(R u91 Z1590 91),Z6389,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2680 116),Z7290,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5116,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u37 Z1961 37),Z6755,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,Z7633,Z2889,Z2889⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4244,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5747,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),Z7042,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),(R Z7773 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z566 16),Z4576,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1495 u85 85),Z6130,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2497 57),Z7177,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3323⟩,⟨⟨(R u16 Z796 16),(R Z4834 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1634,Z6474,Z1634,Z1634⟩,⟨(R u116 Z2697 116),Z7341,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R Z3988 u8 8),Z88,Z88⟩,⟨Z1167,Z5172,Z1167,Z1167⟩,⟨(R Z2032 u38 38),Z6794,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2939 121),Z7658,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z385,Z4312,Z385,Z385⟩,⟨Z1356,Z5788,Z1356,Z1356⟩,⟨(R u37 Z2291 37),(R Z7067 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3183 u46 46),(R Z7852 u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z639 u5 5),Z4644,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u22 Z1514 22),Z6190,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2565 u52 52),Z7227,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3388⟩,⟨⟨(R u22 Z896 22),(R Z4888 u8 8),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1726,Z6516,Z1726,Z1726⟩,⟨Z2753,Z7365,Z2753,Z2753⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1202 22),Z5538,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z6828 u128 128),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2955 57),Z7695,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z472,Z4436,Z472,Z472⟩,⟨(R u91 Z1389 91),Z5982,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2374 110),Z7116,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3257⟩,⟨⟨(R u70 Z705 70),Z4708,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1550 u86 86),Z6258,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2613,(R Z7249 u104 104),Z2613,Z2613⟩,Z3471⟩,⟨⟨(R u27 Z951 27),Z4945,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1812,Z6564,Z1812,Z1812⟩,⟨Z2813,Z7507,Z2813,Z2813⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1031 116),Z5028,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1885 37),Z6737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2861,Z7537,Z2861,Z2861⟩⟩,⟨⟨Z189,Z4184,Z189,Z189⟩,⟨(R Z1249 u86 86),Z5709,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2207,(R Z6860 u104 104),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7740 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨(R u91 Z1425 91),(R Z6025 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,(R Z7147 u104 104),Z2429,Z2429⟩,Z3279⟩,⟨⟨(R Z772 u80 80),(R Z4772 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1597 91),Z6451,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2685 116),Z7309,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1108 22),Z5121,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u37 Z1971 37),Z6762,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),Z7640,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z331,Z4264,Z331,Z331⟩,⟨Z1326,Z5751,Z1326,Z1326⟩,⟨(R u108 Z2266 108),Z7048,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3142 121),Z7789,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4592,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1500,(R Z6140 u104 104),Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z7183,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3337⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4849 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6490 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u37 Z2703 37),(R Z7345 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4016 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5258,Z1181,Z1181⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6798 u104 104),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R Z7665 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4384,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1374 27),Z5851,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7086,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u110 Z3194 110)⟩,⟨⟨Z647,Z4660,Z647,Z647⟩,⟨Z1519,(R Z6201 u104 104),Z1519,Z1519⟩,⟨(R u116 Z2571 116),Z7233,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3413⟩,⟨⟨Z918,Z4904,Z918,Z918⟩,⟨(R Z1737 u38 38),(R Z6530 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2768 22),(R Z7372 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3712⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4100,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1208,Z5598,Z1208,Z1208⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6834,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2975 121),Z7702,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z481,Z4456,Z481,Z481⟩,⟨(R u91 Z1393 91),Z5987,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z7120 u104 104),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u110 (R u70 Z715 70) 110),Z4724,(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨(R u27 Z1554 27),Z6286,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),(R Z7256 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3509⟩,⟨⟨(R u91 Z977 91),Z4972,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,Z6582,Z1817,Z1817⟩,⟨Z2827,Z7512,Z2827,Z2827⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z5062,Z1036,Z1036⟩,⟨(R u101 Z1896 101),Z6743,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2868,(R Z7544 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z193,Z4207,Z193,Z193⟩,⟨(R Z1253 u86 86),Z5716,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2254 108),Z6876,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7747 u104 104) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z534,Z4544,Z534,Z534⟩,⟨(R u91 Z1429 91),Z6101,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z7164,Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u16 Z778 16),(R Z4788 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1614 16),Z6455,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2689 116),Z7315,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1151 21),Z5139,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1995 101),Z6768,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2926 57),(R Z7644 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z343,Z4280,Z343,Z343⟩,⟨Z1331,Z5770,Z1331,Z1331⟩,⟨(R u108 Z2270 108),Z7054,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3150 121),(R Z7796 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4608,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1505 22),Z6162,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2547,Z7203,Z2547,Z2547⟩,Z3352⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4861 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,Z6495,Z1659,Z1659⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7352 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z5297,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z6805 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R Z7681 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4404,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z5872,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z7093,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u110 Z3204 110)⟩,⟨⟨(R Z670 u69 69),Z4676,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1532,Z6224,Z1532,Z1532⟩,⟨(R u116 Z2581 116),Z7238,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3432⟩,⟨⟨(R Z931 u86 86),Z4909,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1762,Z6536,Z1762,Z1762⟩,⟨Z2784,Z7389,Z2784,Z2784⟩,Z3718⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4120,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 Z1216 22),Z5604,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u108 Z2158 108),Z6839,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2979 121),(R Z7709 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z488,Z4472,Z488,Z488⟩,⟨(R u27 Z1397 27),Z5993,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,(R Z7127 u128 128),Z2389,Z2389⟩,Z3267⟩,⟨⟨(R u16 Z725 16),(R Z4734 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1565 27),Z6356,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2627 116),Z7263,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3524⟩,⟨⟨Z989,Z4984,Z989,Z989⟩,⟨Z1825,(R Z6612 u104 104),Z1825,Z1825⟩,⟨Z2837,Z7519,Z2837,Z2837⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5072,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6750,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2875,(R Z7560 u128 128),Z2875,Z2875⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u86 86) u102 102),Z4224,(R (R (R u70 (R Z296 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u86 86) u102 102)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5734,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),(R Z6883 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),Z7766,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4560,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,Z6107,Z1470,Z1470⟩,⟨(R u16 Z2455 16),(R Z7171 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3289⟩,⟨⟨(R u16 Z784 16),(R Z4827 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1622 16),Z6459,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u116 Z2693 116),Z7334,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1158,Z5145,Z1158,Z1158⟩,⟨(R u101 Z1999 101),Z6774,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),(R Z7651 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4296,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1352,Z5778,Z1352,Z1352⟩,⟨(R u108 Z2275 108),Z7059,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3169,(R (R Z7816 u104 104) u128 128),Z3169,Z3169⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨Z1510,Z6178,Z1510,Z1510⟩,⟨Z2560,(R Z7207 u104 104),Z2560,Z2560⟩,Z3382⟩,⟨⟨Z885,(R Z4869 u8 8),Z885,Z885⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6502 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),Z7359,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),Z5343,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2137,(R Z6821 u104 104),Z2137,Z2137⟩,⟨(R u57 Z2951 57),Z7688,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z460,Z4420,Z460,Z460⟩,⟨(R u91 Z1384 91),Z5966,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2359 110),Z7109,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3220⟩,⟨⟨Z677,Z4692,Z677,Z677⟩,⟨Z1545,Z6238,Z1545,Z1545⟩,⟨Z2587,Z7245,Z2587,Z2587⟩,Z3446⟩,⟨⟨(R Z935 u86 86),Z4915,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1774,Z6552,Z1774,Z1774⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7397 u128 128),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3724⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,⟨Z1234,Z5619,Z1234,Z1234⟩,⟨(R Z2193 u44 44),Z6846,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z7725,Z2998,Z2998⟩⟩,⟨⟨Z501,Z4492,Z501,Z501⟩,⟨(R u27 Z1401 27),(R Z6000 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,Z7134,Z2404,Z2404⟩,Z3271⟩,⟨⟨(R u16 Z733 16),(R Z4755 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1580 91),Z6366,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2676 116),(R Z7270 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3564⟩,⟨⟨(R Z1013 u52 52),Z4995,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6628 u104 104) u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2850,(R Z7523 u104 104),Z2850,Z2850⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3822,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,Z5008,Z1027,Z1027⟩,⟨(R u116 Z1860 116),Z6732,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2857,(R Z7531 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z186,Z4168,Z186,Z186⟩,⟨Z1245,Z5689,Z1245,Z1245⟩,⟨(R u108 Z2201 108),Z6854,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7736,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z509,Z4516,Z509,Z509⟩,⟨(R u91 Z1422 91),Z6020,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2417,Z7142,Z2417,Z2417⟩,Z3276⟩,⟨⟨Z768,(R Z4768 u8 8),Z768,Z768⟩,⟨(R u91 Z1591 91),Z6390,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2682 116),(R Z7291 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5117,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1962 37),(R Z6756 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u116 Z2892 116),Z7634,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4248,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨(R u108 Z2263 108),Z7043,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3136 121),(R Z7774 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4580,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨(R u57 Z2503 57),Z7178,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3326⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4838 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1643,Z6482,Z1643,Z1643⟩,⟨(R u116 Z2698 116),(R Z7342 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3996 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,Z5189,Z1168,Z1168⟩,⟨(R (R Z2033 u8 8) u38 38),Z6795,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7659 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u70 Z391 70),Z4372,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1357,Z5820,Z1357,Z1357⟩,⟨(R u37 Z2294 37),Z7083,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z640 u5 5),Z4648,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u22 Z1515 22),Z6194,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2567 u52 52),Z7228,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3390⟩,⟨⟨Z898,(R Z4898 u8 8),Z898,Z898⟩,⟨(R Z1734 u38 38),Z6522,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2754,Z7367,Z2754,Z2754⟩,Z3696⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,⟨(R u22 Z1203 22),Z5550,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6829,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2956 57),(R Z7696 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z475,Z4444,Z475,Z475⟩,⟨(R u91 Z1390 91),Z5983,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z7117 u128 128),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u110 (R u70 Z706 70) 110),Z4712,(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨(R Z1551 u86 86),Z6274,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2616 u52 52),Z7252,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3472⟩,⟨⟨(R u27 Z954 27),Z4946,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,(R Z6568 u128 128),Z1813,Z1813⟩,⟨Z2815,Z7509,Z2815,Z2815⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1033 116),Z5039,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6738,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2862,(R Z7538 u128 128),Z2862,Z2862⟩⟩,⟨⟨Z190,Z4188,Z190,Z190⟩,⟨(R Z1250 u86 86),Z5710,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2222,(R Z6861 u104 104),Z2222,Z2222⟩,⟨Z3052,(R Z7743 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z518 27),Z4532,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),(R Z6026 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,(R Z7149 u104 104),Z2430,Z2430⟩,Z3280⟩,⟨⟨(R Z773 u80 80),(R Z4774 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z6452,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2686 116),Z7310,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1110 22),Z5123,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1972 37),(R Z6763 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),Z7641,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,Z4268,Z334,Z334⟩,⟨Z1328,Z5752,Z1328,Z1328⟩,⟨(R u108 Z2267 108),Z7050,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3143 121),(R Z7790 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4596,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1501,Z6150,Z1501,Z1501⟩,⟨(R u121 Z2532 121),Z7185,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3339⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4852 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6491 u128 128),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7348,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4020 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z6801,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4388,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z5869,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z7087 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u110 Z3201 110)⟩,⟨⟨(R Z666 u69 69),Z4664,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1527,(R Z6202 u104 104),Z1527,Z1527⟩,⟨(R u116 Z2578 116),Z7235,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3415⟩,⟨⟨Z924,Z4905,Z924,Z924⟩,⟨(R Z1759 u102 102),(R Z6531 u128 128),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u22 Z2771 22),(R Z7374 u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4108,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1210,Z5599,Z1210,Z1210⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6836,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2976 121),Z7703,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z482,Z4460,Z482,Z482⟩,⟨Z1394,Z5988,Z1394,Z1394⟩,⟨(R u110 (R Z2381 u102 102) 110),Z7123,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,Z3263⟩,⟨⟨(R u110 Z716 110),Z4728,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1558 27),Z6288,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2623 116),(R Z7257 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3512⟩,⟨⟨(R u91 Z980 91),Z4979,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z6590,Z1818,Z1818⟩,⟨Z2829,Z7513,Z2829,Z2829⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5066,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1898 101),Z6745,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2869,(R (R Z7545 u104 104) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u70 Z284 70),Z4208,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5718,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6877 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7760,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4548,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z6102,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,Z7165,Z2443,Z2443⟩,Z3284⟩,⟨⟨(R u16 Z780 16),(R Z4815 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1616 16),Z6456,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u116 Z2690 116),Z7318,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1152 21),Z5141,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1996 101),Z6769,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z7647,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4284,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,Z5771,Z1348,Z1348⟩,⟨(R u108 Z2271 108),Z7056,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3155,(R Z7809 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),Z4612,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,(R Z6166 u128 128),Z1507,Z1507⟩,⟨Z2548,Z7204,Z2548,Z2548⟩,Z3353⟩,⟨⟨(R u65 Z859 65),(R Z4862 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6497,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7353,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,Z5309,Z1194,Z1194⟩,⟨Z2112,Z6818,Z2112,Z2112⟩,⟨(R u57 Z2948 57),Z7685,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4408,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z5958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z7094 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3206 u128 128)⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨Z1538,Z6226,Z1538,Z1538⟩,⟨(R u116 Z2582 116),Z7239,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3441⟩,⟨⟨(R Z932 u86 86),Z4910,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1763 u102 102),(R Z6538 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2790,Z7390,Z2790,Z2790⟩,Z3719⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4123,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1219,Z5605,Z1219,Z1219⟩,⟨(R u110 Z2160 110),(R Z6840 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2980 121),(R Z7710 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z497,Z4476,Z497,Z497⟩,⟨(R u27 Z1398 27),Z5994,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z7128,Z2392,Z2392⟩,Z3268⟩,⟨⟨(R u16 Z726 16),(R Z4738 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1566 27),Z6358,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,(R Z7264 u128 128),Z2646,Z2646⟩,Z3539⟩,⟨⟨Z995,Z4985,Z995,Z995⟩,⟨Z1831,(R Z6618 u104 104),Z1831,Z1831⟩,⟨Z2839,Z7520,Z2839,Z2839⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5077,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨Z1958,Z6752,Z1958,Z1958⟩,⟨Z2879,Z7564,Z2879,Z2879⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u86 86) u102 102),Z4228,(R (R (R u70 (R Z297 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u86 86) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5735,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),Z7037,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),(R Z7767 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4564,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z7172 u128 128),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3317⟩,⟨⟨(R u16 Z787 16),(R Z4828 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1625 16),Z6460,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u116 Z2694 116),(R Z7335 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3975 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1160 21),Z5147,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2000 101),Z6776,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),(R Z7652 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4300,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1353,Z5782,Z1353,Z1353⟩,⟨Z2276,(R Z7060 u104 104),Z2276,Z2276⟩,⟨Z3173,Z7846,Z3173,Z3173⟩⟩,⟨⟨Z628,Z4628,Z628,Z628⟩,⟨(R u22 Z1511 22),Z6185,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2561,Z7210,Z2561,Z2561⟩,Z3384⟩,⟨⟨Z887,(R Z4883 u8 8),Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6503 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),Z7360,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),Z5381,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6824,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2952 57),(R Z7689 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z463,Z4424,Z463,Z463⟩,⟨(R u91 Z1385 91),Z5974,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2367 110),(R Z7110 u104 104),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3221⟩,⟨⟨(R u16 Z683 16),Z4696,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1547 u86 86),Z6246,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2592,Z7246,Z2592,Z2592⟩,Z3449⟩,⟨⟨Z936,Z4918,Z936,Z936⟩,⟨Z1775,Z6558,Z1775,Z1775⟩,⟨(R (R Z2804 u86 86) u102 102),Z7502,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3750⟩⟩,⟨⟨⟨Z180,Z4144,Z180,Z180⟩,⟨Z1235,Z5634,Z1235,Z1235⟩,⟨(R Z2194 u44 44),(R Z6847 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7726 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z504,Z4500,Z504,Z504⟩,⟨(R u27 Z1402 27),Z6012,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2406,Z7135,Z2406,Z2406⟩,Z3272⟩,⟨⟨(R u16 Z734 16),(R Z4757 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1584 91),Z6368,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2677 116),Z7284,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3568⟩,⟨⟨(R Z1014 u52 52),Z4998,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1853 108),Z6682,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2853,Z7526,Z2853,Z2853⟩,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33088 ok33088)
