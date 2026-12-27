import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082819614) (lf 57349) (lf 57349)) (node (lf 15906250925) (lf 16577822828) (lf 15906250925) (lf 15906250925)) (lf 5436465167) (lf 2007267)) (node (node (lf 783713206245908614) (lf 963880284506996808) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515687) (lf 130852219371546) (lf 1515687) (lf 1515687)) (lf 16711950489) (lf 114852565098911132447113276)) (node (node (lf 32437673615379) (lf 1008922874427998292) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021045) (lf 7231916398394055458848) (lf 139100906021045) (lf 139100906021045)) (lf 70925010313249) (lf 141304224751809)) (node (node (lf 10625756950164884652056) (lf 9150611973642008690728) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 565315) (lf 13282196221107966115880) (lf 3178821))) (node (node (node (lf 1597603) (lf 900827138327379996) (lf 1597603) (lf 1597603)) (node (lf 11745419407) (lf 1112511166905303108) (lf 11745419407) (lf 11745419407)) (lf 5839167571) (lf 7852564533)) (node (node (lf 1269907) (lf 1008923977362178134) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 120958090969136) (lf 8120639541) (lf 8120639541)) (lf 14967070931) (lf 139104664395965)) (node (node (lf 51131384569883) (lf 9297915703657241051164) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592303) (lf 8781532981377116962864) (lf 4362592303) (lf 4362592303)) (lf 15772475619) (lf 3211529)) (node (node (lf 1335331) (lf 9150539925943575281722) (lf 1335331) (lf 1335331)) (lf 8412670170696942895236) (lf 8389501029) (lf 3244369))) (node (node (node (lf 11208302727) (lf 1135014319756378152) (lf 11208302727) (lf 11208302727)) (node (lf 97318524526737) (lf 9127460872) (lf 97318524526737) (lf 97318524526737)) (lf 1810645) (lf 2040055)) (node (node (lf 2080579607) (lf 1144040762276560998) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 129755526299716) (lf 1531963) (lf 1531963)) (lf 139103053717661) (lf 141304358887615)) (node (node (lf 34636831121423) (lf 9150593952646429409308) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325167) (lf 8781641078763290329156) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3326235)) (node (node (lf 15503515811) (lf 9372081006510169096264) (lf 15503515811) (lf 15503515811)) (lf 5436416071) (lf 7449927727) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 1135014320561684532) (lf 110512261177481) (lf 110512261177481)) (node (lf 417827) (lf 96766553096206) (lf 417827) (lf 417827)) (lf 15101255893) (lf 16980599019)) (node (node (lf 1261038684137005064) (lf 774706006990356510) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 33539064504349) (lf 130856648556636) (lf 33539064504349) (lf 33539064504349)) (lf 140202699579551) (lf 8658083905)) (node (node (lf 122606218043535) (lf 7822194198753371848744) (lf 122606218043535) (lf 122606218043535)) (lf 141300197744801) (lf 6913040457) (lf 3424565)) (node (node (lf 96768366002312) (lf 12013649934) (lf 96768366002312) (lf 96768366002312)) (lf 1794253) (lf 7449747505) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 116561319952468) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 17181892736) (lf 1433647) (lf 1433647)) (lf 7449862223) (lf 2056419)) (node (node (lf 927837191354310790) (lf 1117002671837872200) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466535) (lf 107762877497376) (lf 1466535) (lf 1466535)) (lf 1117015867253227672) (lf 141304224768189)) (node (node (lf 85232590957989897410068490) (lf 1135032460087623780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557138589) (lf 8781442900588476366880) (lf 106115557138589) (lf 106115557138589)) (lf 141302345490653) (lf 1157564759124410560)) (node (node (lf 106113677910161) (lf 9150485875051465343020) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 7449960547) (lf 3293509))) (node (node (node (lf 565253) (lf 963877533244899358) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 1112519962998456388) (lf 131404458745999) (lf 131404458745999)) (lf 1744981) (lf 16712114389)) (node (node (lf 12147957907) (lf 1144031966183538774) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 140749300564016) (lf 3825541145) (lf 3825541145)) (lf 16846119067) (lf 9445872513900345000124)) (node (node (lf 121506840682651) (lf 9297942725255005323292) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341791) (lf 8781713125362212110384) (lf 4228341791) (lf 4228341791)) (lf 7315693637) (lf 3211535)) (node (node (lf 6778429481) (lf 8412724209487914467392) (lf 6778429481) (lf 6778429481)) (lf 98530627489893313900199942) (lf 13429788191944845590572) (lf 3391829))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 106114751766697) (lf 130851011411976) (lf 106114751766697) (lf 106114751766697)) (lf 14832804037) (lf 2039929)) (node (node (lf 10671546515) (lf 756690508969213980) (lf 10671546515) (lf 10671546515)) (node (lf 12685107355) (lf 120959567364166) (lf 12685107355) (lf 12685107355)) (lf 9298167940976811278492) (lf 9445881521099734106302)) (node (node (lf 88521357615247) (lf 9150620974244193681436) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221944865) (lf 990900775847329862) (lf 35738221944865) (lf 35738221944865)) (lf 7449927719) (lf 3326241)) (node (node (lf 8486285992611741450374) (lf 9150621005030519259220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120437257) (lf 1144045712696983758) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 1008913531397734458) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466531) (lf 120955809267726) (lf 1466531) (lf 1466531)) (lf 16711950551) (lf 17114816731)) (node (node (lf 88520954929289) (lf 1008898685172187176) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977629) (lf 140752387571806) (lf 35738221977629) (lf 35738221977629)) (lf 9371954918371161129118) (lf 8658067521)) (node (node (lf 8191210140627843104918) (lf 7822257249148155150376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 843817) (lf 3408183)) (node (node (lf 12550791341) (lf 12013928496) (lf 12550791341) (lf 12550791341)) (lf 1925327) (lf 8657936465) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 878294296514854936) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 1112496872717058108) (lf 12819243183) (lf 12819243183)) (lf 16040714439) (lf 2007157)) (node (node (lf 97317584773257) (lf 1144024269602144328) (lf 97317584773257) (lf 97317584773257)) (node (lf 2023615) (lf 122056528871456) (lf 2023615) (lf 2023615)) (lf 6376104027) (lf 141304224719085)) (node (node (lf 120409073901723) (lf 9371846792941266337816) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472861) (lf 999887084515360800) (lf 139101174472861) (lf 139101174472861)) (lf 141302345490593) (lf 1157563659344150720)) (node (node (lf 123708011454621) (lf 9150611975841031946284) (lf 123708011454621) (lf 123708011454621)) (lf 11953868501719538221060) (lf 16846266603) (lf 3227975))) (node (node (node (lf 1105927) (lf 878297596123529256) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1112519964743286878) (lf 3288719401) (lf 3288719401)) (lf 1531287651155091538) (lf 16980549813)) (node (node (lf 14295670941) (lf 1135030264486920288) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 122058407919676) (lf 12416622761) (lf 12416622761)) (lf 53332555767837) (lf 2089087)) (node (node (lf 14832378013) (lf 8412616103305648078876) (lf 14832378013) (lf 14832378013)) (node (lf 12953575611) (lf 8707755023276515573828) (lf 12953575611) (lf 12953575611)) (lf 130307497681093) (lf 3375385)) (node (node (lf 1368103) (lf 9371909869724328706120) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 1135037413930598604) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 900827139535339566) (lf 40134926082057) (lf 40134926082057)) (node (lf 7084346957107568115856) (lf 882780299124572168) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12618104422856248672278) (lf 17249018041)) (node (node (lf 14429642887) (lf 864776900026302492) (lf 14429642887) (lf 14429642887)) (node (lf 16845889723) (lf 140750776959046) (lf 16845889723) (lf 16845889723)) (lf 69825498701911) (lf 2105473)) (node (node (lf 122606352326807) (lf 9372080982320913285148) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268288176160) (lf 1071977664975962192) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 131407143297191) (lf 3260709)) (node (node (lf 401449) (lf 9372081013107238862932) (lf 401449) (lf 401449)) (lf 110514274869385) (lf 1144045712428351662) (lf 3359091))) (node (node (node (lf 122891) (lf 954870336271843392) (lf 122891) (lf 122891)) (node (lf 12685090997) (lf 140747018862606) (lf 12685090997) (lf 12685090997)) (lf 15101239497) (lf 2072701)) (node (node (lf 12416393353) (lf 864793392700719162) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 8117288046444081840142) (lf 68723570810909) (lf 68723570810909)) (lf 53332690051153) (lf 70926620958785)) (node (node (lf 1318945) (lf 8412616109902717845544) (lf 1318945) (lf 1318945)) (lf 141300197695649) (lf 827433) (lf 3391803)) (node (node (lf 128655344107682) (lf 13289021510) (lf 128655344107682) (lf 128655344107682)) (lf 1053962173398220994) (lf 663601) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 1035935126880305176) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 107764152664132) (lf 131403519221927) (lf 131403519221927)) (lf 16040714383) (lf 8389566565)) (node (node (lf 792721505079378056) (lf 1035944475614822484) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 9076653869361316282518) (lf 103365904662576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 14967087323) (lf 141304224653501)) (node (node (lf 981886983952621714) (lf 7379454319987958022172) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905906333) (lf 9445732852826087604256) (lf 139100905906333) (lf 139100905906333)) (lf 1153045214564941984) (lf 3514795)) (node (node (lf 7084274890716363292816) (lf 9298194936729743179822) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 1958123) (lf 3260747))) (node (node (node (lf 2617368583) (lf 963877533915988008) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 96766150443016) (lf 4362477609) (lf 4362477609)) (lf 14295916741) (lf 991351)) (node (node (lf 954862087250788484) (lf 1135032463510175844) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526425) (lf 108864805060676) (lf 12953526425) (lf 12953526425)) (lf 12839492374438441861148) (lf 141304358985967)) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 999906875724660804) (lf 12819325103) (lf 12819325103)) (lf 129757741859012) (lf 3162395)) (node (node (lf 11745435815) (lf 9298185943824139583560) (lf 11745435815) (lf 11745435815)) (lf 1646665) (lf 9298226494919463764140) (lf 3342685))) (node (node (node (lf 9740205152083657170950) (lf 878304193998700596) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 864788446912512144) (lf 9445624753240890982408) (lf 864788446912512144) (lf 864788446912512144)) (lf 14967038151) (lf 8389615723)) (node (node (lf 1261025489527685128) (lf 1026906486611935260) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738222026805) (lf 15972810832) (lf 35738222026805) (lf 35738222026805)) (lf 105784551419033653416149022) (lf 8658083961)) (node (node (lf 87421577519247) (lf 9371846796239801221150) (lf 87421577519247) (lf 87421577519247)) (lf 106115691421857) (lf 1108016365720617126) (lf 3178801)) (node (node (lf 97318121824393) (lf 9150621013826612281444) (lf 97318121824393) (lf 97318121824393)) (lf 876635) (lf 7449976881) (lf 3252619))) (node (node (node (lf 9961593105863866925062) (lf 1035935129564659776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 466967) (lf 10335420442) (lf 466967) (lf 466967)) (lf 14295834777) (lf 68726792364093)) (node (node (lf 10805780617) (lf 1026930675867746376) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 8707754993589701623822) (lf 106115557187741) (lf 106115557187741)) (lf 53332689952801) (lf 141304358969569)) (node (node (lf 53330676293663) (lf 8486457129393218813992) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595545760) (lf 991305) (lf 3375425)) (node (node (lf 7315267629) (lf 2023504) (lf 7315267629) (lf 7315267629)) (lf 129757137707204) (lf 1007699) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 107213659177000) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 15973376110) (lf 15906349229) (lf 15906349229)) (lf 6375989319) (lf 2007219)) (node (node (lf 927828394321764486) (lf 1008916280780783688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515671) (lf 140747824168986) (lf 1515671) (lf 1515671)) (lf 16711753881) (lf 114852675792886373586534460)) (node (node (lf 85232590831888008332066826) (lf 1026937272937513044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021037) (lf 8117360113933724549152) (lf 139100906021037) (lf 139100906021037)) (lf 70925010214945) (lf 141304224555201)) (node (node (lf 10625756967207516225564) (lf 9150620980841263448104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 581699) (lf 1925227) (lf 3195205))) (node (node (node (lf 873787397950718084) (lf 1035935127148740636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819226767) (lf 1062957276212330564) (lf 12819226767) (lf 12819226767)) (lf 14698586323) (lf 7852433461)) (node (node (lf 1728659) (lf 1035945575126450262) (lf 1728659) (lf 1728659)) (node (lf 4362543145) (lf 122057602613296) (lf 4362543145) (lf 4362543145)) (lf 16846151899) (lf 139104127525053)) (node (node (lf 51131384602653) (lf 9371702679952213475356) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592287) (lf 891809488611885104) (lf 4362592287) (lf 4362592287)) (lf 15504007331) (lf 3227913)) (node (node (lf 1368227) (lf 9298113878533520130106) (lf 1368227) (lf 1368227)) (lf 8412670172895966150788) (lf 7315693613) (lf 3260753))) (node (node (node (lf 13355786375) (lf 1144021519011135528) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783081) (lf 120955406614536) (lf 106114751783081) (lf 106114751783081)) (lf 16443416773) (lf 2089207)) (node (node (lf 5838675991) (lf 1135043458626453624) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025091634) (lf 130855037943876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9298167940976811344076) (lf 140204578824415)) (node (node (lf 52229017165839) (lf 9298167905236374257692) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 8707863109667572662340) (lf 17114325151) (lf 17114325151)) (lf 7449927779) (lf 3178785)) (node (node (lf 11745419399) (lf 8412724220483030745172) (lf 11745419399) (lf 11745419399)) (lf 44535120453641) (lf 8523735087) (lf 3342687))) (node (node (node (lf 110512261243017) (lf 1144021519816441908) (lf 110512261243017) (lf 110512261243017)) (node (lf 417811) (lf 107761669537806) (lf 417811) (lf 417811)) (lf 16711868629) (lf 16980599003)) (node (node (lf 10805780631) (lf 1008893187614048286) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 140752253354076) (lf 68723570860085) (lf 68723570860085)) (lf 9371954918371161194702) (lf 70927023611969)) (node (node (lf 122608365592719) (lf 8412490009113151242280) (lf 122608365592719) (lf 122608365592719)) (lf 106115557171377) (lf 6913040425) (lf 3506485)) (node (node (lf 101166412513416) (lf 16577052686) (lf 101166412513416) (lf 101166412513416)) (lf 1925325) (lf 1056877) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 125357412974692) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 98416626106394) (lf 61026184060943) (lf 61026184060943)) (lf 6375989263) (lf 2056403)) (node (node (lf 88520417992841) (lf 1135017070347386952) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466519) (lf 108862389141536) (lf 1466519) (lf 1466519)) (lf 1117015867253129368) (lf 139105067180253)) (node (node (lf 102815008792731) (lf 1135033559599251558) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 8781496943784004911136) (lf 139101174472885) (lf 139101174472885)) (lf 123710025212065) (lf 9482770506747171569856)) (node (node (lf 106113677893785) (lf 9371846803936382615596) (lf 106113677893785) (lf 106113677893785)) (lf 1859779) (lf 8255299691) (lf 3342661))) (node (node (node (lf 1122437) (lf 1008913529518686238) (lf 1122437) (lf 1122437)) (node (lf 8781505959783715618958) (lf 135802974240838) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 51132995625029) (lf 16712114357)) (node (node (lf 12147990681) (lf 1026943873429831776) (lf 12147990681) (lf 12147990681)) (node (lf 8120639529) (lf 107764756545596) (lf 8120639529) (lf 8120639529)) (lf 9224371956933029675162) (lf 9445872513899808129212)) (node (node (lf 12684861595) (lf 7379535384781250838556) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 891820483728162884) (lf 8523341883) (lf 8523341883)) (lf 893029) (lf 3244303)) (node (node (lf 10773132750418941853700) (lf 8412670170690432434248) (lf 10773132750418941853700) (lf 10773132750418941853700)) (lf 98531217785703672605851654) (lf 139104127639781) (lf 3490133))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 97318390276241) (lf 140746616209416) (lf 97318390276241) (lf 97318390276241)) (lf 1761367) (lf 13872528070710259515448)) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 16845873339) (lf 122059079008326) (lf 16845873339) (lf 16845873339)) (lf 9298154428528259072156) (lf 9445881521099733975230)) (node (node (lf 105014166282395) (lf 9298194926834138529820) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 999907975236288582) (lf 70922862567457) (lf 70922862567457)) (lf 6912794663) (lf 3178789)) (node (node (lf 1384489) (lf 9298194957620464107604) (lf 1384489) (lf 1384489)) (lf 4899512329) (lf 1144045712696983726) (lf 3309929))) (node (node (node (lf 7379454317793297612932) (lf 1135014320964337722) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 122055320911886) (lf 1466515) (lf 1466515)) (lf 15101255833) (lf 17114816699)) (node (node (lf 10805780617) (lf 954857688666898476) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311925) (lf 130857722298476) (lf 68723839311925) (lf 68723839311925)) (lf 9371954918370892693662) (lf 70926889394241)) (node (node (lf 8191210140627843104910) (lf 9297996775047603634216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197728417) (lf 8121016393) (lf 3424567)) (node (node (lf 102266259734690) (lf 16577331248) (lf 102266259734690) (lf 102266259734690)) (lf 1794243) (lf 7315529777) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 11879702671) (lf 891820483057057843) (lf 11879702671) (lf 11879702671)) (lf 13893165199) (lf 8389599349)) (node (node (lf 87970662170760) (lf 963886881576763476) (lf 87970662170760) (lf 87970662170760)) (node (lf 1368215) (lf 129753110380576) (lf 1368215) (lf 1368215)) (lf 6241869907) (lf 141304224719069)) (node (node (lf 837756402579759250) (lf 8412724187497681911832) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996946589) (lf 1153009474127659040) (lf 103915996946589) (lf 103915996946589)) (lf 17248821469) (lf 3162371)) (node (node (lf 106113677861009) (lf 9150620983040286703660) (lf 106113677861009) (lf 106113677861009)) (lf 11953940559313576148996) (lf 1941739) (lf 3342663))) (node (node (node (lf 1006706695) (lf 878300894658461736) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 78074452492296) (lf 4362477615) (lf 4362477615)) (lf 1531287650685304900) (lf 16443547861)) (node (node (lf 810733705035399300) (lf 1144037463741677664) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 129754989428796) (lf 12416622745) (lf 12416622745)) (lf 68725987057693) (lf 70927023726687)) (node (node (lf 121508719763613) (lf 8486403079600620503068) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575599) (lf 8781541999571487998020) (lf 12953575599) (lf 12953575599)) (lf 134706081079493) (lf 3408153)) (node (node (lf 3154452519) (lf 9371954905720602493000) (lf 3154452519) (lf 3154452519)) (lf 8486430125394151096454) (lf 1135037413930598572) (lf 3178845))) (node (node (node (lf 9740061028098481635332) (lf 1035935128356700206) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 864788446912544936) (lf 9445615746041636225032) (lf 864788446912544936) (lf 864788446912544936)) (lf 12618104419007622332438) (lf 1153058410315284664)) (node (node (lf 7895918115861830975622) (lf 900805697045331996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 14764703824) (lf 16845856923) (lf 16845856923)) (lf 53332690001951) (lf 8658083965)) (node (node (lf 105014166282383) (lf 8264916051025648255006) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268019740704) (lf 1153042459476590672) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1108016365720846534) (lf 3309861)) (node (node (lf 3825541129) (lf 9298185957018279116896) (lf 3825541129) (lf 3825541129)) (lf 13490512009) (lf 9372022478413690945710) (lf 3391859))) (node (node (node (lf 221195) (lf 963877535526600768) (lf 221195) (lf 221195)) (node (lf 16443220149) (lf 87971265249306) (lf 16443220149) (lf 16443220149)) (lf 16711950549) (lf 70926889492573)) (node (node (lf 1253513) (lf 1026926277821235264) (lf 1253513) (lf 1253513)) (node (lf 95509714830349899919687708) (lf 8191075022739054264334) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 70925010329693) (lf 8657838145)) (node (node (lf 18144022470681) (lf 8486403086197690269736) (lf 18144022470681) (lf 18144022470681)) (lf 141300197630113) (lf 8121000009) (lf 3522875)) (node (node (lf 128655344124066) (lf 655411) (lf 128655344124066) (lf 128655344124066)) (lf 14832738501) (lf 8657707057) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1116999920173121560) (lf 1597575) (lf 1597575)) (node (lf 105015240155279) (lf 135802840023108) (lf 105015240155279) (lf 105015240155279)) (lf 1071978770998018190) (lf 8389566549)) (node (node (lf 96767761850504) (lf 1117009268907638868) (lf 96767761850504) (lf 96767761850504)) (node (lf 4362543157) (lf 107763951239216) (lf 4362543157) (lf 4362543157)) (lf 14832853203) (lf 141304224522429)) (node (node (lf 1286173) (lf 8412471988117571960860) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 8781713116566119088160) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7181475939) (lf 3547567)) (node (node (lf 8265006124671624773784) (lf 9298276001523035996206) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8412670172896167502018) (lf 1925347) (lf 3342667))) (node (node (node (lf 4764852231) (lf 1026927928699289640) (lf 4764852231) (lf 4764852231)) (node (lf 11215908654132681343016) (lf 103363220307976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1745107) (lf 1040503)) (node (node (lf 954862087519223940) (lf 1144039662764933220) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711688377) (lf 13153992772) (lf 16711688377) (lf 16711688377)) (lf 123709890977949) (lf 141304358985951)) (node (node (lf 18144022454287) (lf 9150539909450900865052) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 1062957271447371844) (lf 12819325087) (lf 12819325087)) (lf 134155788370116) (lf 3195163)) (node (node (lf 11342766215) (lf 9371972920119112007752) (lf 11342766215) (lf 11342766215)) (lf 44535120453701) (lf 1135037413527748780) (lf 3162463))) (node (node (node (lf 9740205152083657170948) (lf 878307492533633076) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 864788446778294416) (lf 999873890375827464) (lf 864788446778294416) (lf 864788446778294416)) (lf 14967038103) (lf 8389615675)) (node (node (lf 1261038684137005078) (lf 1116978479159509020) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 35738222026797) (lf 17180917840) (lf 35738222026797) (lf 35738222026797)) (lf 105785658228184424664186910) (lf 70927023808609)) (node (node (lf 122606218076311) (lf 9298113863140357341214) (lf 122606218076311) (lf 122606218076311)) (lf 141300197744829) (lf 9076870067985174806694) (lf 3244337)) (node (node (lf 101716705222793) (lf 9298276032309361573990) (lf 101716705222793) (lf 101716705222793)) (lf 12175328519692063621130) (lf 1056879) (lf 3375481))) (node (node (node (lf 9961593105864873598986) (lf 1116999922857476160) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123072213014) (lf 120956614574106) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16711852185) (lf 114852675792889672658419772)) (node (node (lf 12416393353) (lf 1035937875122503752) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472891) (lf 8781541969884674048014) (lf 139101174472891) (lf 139101174472891)) (lf 70925010329633) (lf 141304358969537)) (node (node (lf 53328528777241) (lf 9298113868637915480104) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595480224) (lf 991273) (lf 3440961)) (node (node (lf 7315365933) (lf 16577691740) (lf 7315365933) (lf 7315365933)) (lf 5436465223) (lf 111830139851395718072385586) (lf 3408255))))) (node (node (node (node (node (lf 286727) (lf 107215269789760) (lf 286727) (lf 286727)) (node (lf 130304812916909) (lf 16577839214) (lf 130304812916909) (lf 130304812916909)) (lf 7449731143) (lf 2056439)) (node (node (lf 927837190414786694) (lf 1026930679290298440) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 2023609) (lf 96767761055776) (lf 2023609) (lf 2023609)) (lf 1117015867253227720) (lf 141304224768237)) (node (node (lf 85232590957989897477251082) (lf 1135023663994601556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139100906021021) (lf 8191147090228696973344) (lf 139100906021021) (lf 139100906021021)) (lf 12987084341976450695200) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 9298194933431208296488) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 7449976939) (lf 3227973))) (node (node (node (lf 73733) (lf 1144021518205829148) (lf 73733) (lf 73733)) (node (lf 16040452239) (lf 1071964470836232243) (lf 16040452239) (lf 16040452239)) (lf 14430134419) (lf 16980582645)) (node (node (lf 10403111059) (lf 1117010368419266646) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 129754184122416) (lf 4362543129) (lf 4362543129)) (lf 14967070875) (lf 9445872513900345131228)) (node (node (lf 10805813403) (lf 9150359765465805717532) (lf 10805813403) (lf 10805813403)) (node (lf 8523358271) (lf 1062946276331094064) (lf 8523358271) (lf 8523358271)) (lf 1876069) (lf 3326217)) (node (node (lf 1859747) (lf 9298276008120105762874) (lf 1859747) (lf 1859747)) (lf 1630279) (lf 8389500973) (lf 3342673))) (node (node (node (lf 10134610055) (lf 878300894926897196) (lf 10134610055) (lf 10134610055)) (node (lf 97318524493969) (lf 122054918258696) (lf 97318524493969) (lf 97318524493969)) (lf 1745093) (lf 2023655)) (node (node (lf 5838725143) (lf 1144050657881211000) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 140750642741316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265136760400524181660) (lf 140203773386943)) (node (node (lf 52228882915343) (lf 9150611967044938924060) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 8781650085962545086532) (lf 1581121) (lf 1581121)) (lf 6913024071) (lf 3211553)) (node (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (lf 4899528713) (lf 69826438324327) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 878307492936286266) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1482931) (lf 108861181181966) (lf 1482931) (lf 1482931)) (lf 14430150809) (lf 16980598971)) (node (node (lf 10268893321) (lf 864783497096069160) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 129757271130206) (lf 68723570860061) (lf 68723570860061)) (lf 8265145767599913156766) (lf 8658067577)) (node (node (lf 7010483411371519295630) (lf 7822203205952626606120) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197728441) (lf 991335) (lf 3522869)) (node (node (lf 828759099802173576) (lf 12013797408) (lf 828759099802173576) (lf 828759099802173576)) (lf 1695939) (lf 893009) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456924602470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567662002214) (lf 1112485875721568288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 7449731087) (lf 2056371)) (node (node (lf 97316511015049) (lf 1144024264971190283) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564839) (lf 10738073632) (lf 1564839) (lf 1564839)) (lf 1117015867118911640) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 9150395792063801491480) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557073053) (lf 882793493264105504) (lf 106115557073053) (lf 106115557073053)) (lf 17248821471) (lf 1157564759124213952)) (node (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 16040960235) (lf 3162439))) (node (node (node (lf 13221568645) (lf 1035935127282958366) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 129754385449040) (lf 1450033) (lf 1450033)) (lf 64327672045637) (lf 16980549861)) (node (node (lf 12147957893) (lf 1035951072684589152) (lf 12147957893) (lf 12147957893)) (node (lf 8120639513) (lf 12617121852) (lf 8120639513) (lf 8120639513)) (lf 1810525) (lf 9335178535360133824700)) (node (node (lf 14832345243) (lf 8486340029205837201436) (lf 14832345243) (lf 14832345243)) (node (lf 4228243487) (lf 8117459212916736180292) (lf 4228243487) (lf 4228243487)) (lf 827461) (lf 3260687)) (node (node (lf 10773348923201055637508) (lf 9298113886230101524552) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 127008023060679) (lf 139104127590573) (lf 3359063))) (node (node (node (lf 13356032135) (lf 1026927928967725100) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766673) (lf 792708306576998408) (lf 106114751766673) (lf 106114751766673)) (lf 52232641470535) (lf 17249018101)) (node (node (lf 10671546503) (lf 810733704497758236) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 129755660517446) (lf 138001394393243) (lf 138001394393243)) (lf 9298167940976408625308) (lf 9445881518900173848766)) (node (node (lf 122606352326811) (lf 9298275991627431346204) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241712) (lf 8707854103567829532742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 131407143526599) (lf 3195173)) (node (node (lf 2751782921) (lf 9298276022413756923988) (lf 2751782921) (lf 2751782921)) (lf 5436416009) (lf 1076488969238724782) (lf 3195245))) (node (node (node (lf 7379454317793767399558) (lf 1144021520219095098) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 129751902421006) (lf 1482805) (lf 1482805)) (lf 16711868617) (lf 16846119099)) (node (node (lf 12416458905) (lf 1135001673762045996) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311917) (lf 140753327095916) (lf 68723839311917) (lf 68723839311917)) (lf 9371950412022486253726) (lf 8658034785)) (node (node (lf 8191210140627843072142) (lf 9298023796645367906344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115288670369) (lf 991333) (lf 3522871)) (node (node (lf 128654538801314) (lf 12617932860) (lf 128654538801314) (lf 128654538801314)) (lf 1925315) (lf 1056849) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 900827138058944536) (lf 1597573) (lf 1597573)) (node (lf 16040468655) (lf 891820490371940420) (lf 16040468655) (lf 16040468655)) (lf 16040845519) (lf 8121131093)) (node (node (lf 96766755192968) (lf 1008922877850550356) (lf 96766755192968) (lf 96766755192968)) (node (lf 2023591) (lf 130852622024736) (lf 2023591) (lf 2023591)) (lf 6241869851) (lf 141304224719037)) (node (node (lf 981871590655615122) (lf 6346436651858344083484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100905971885) (lf 8191345248612301635616) (lf 139100905971885) (lf 139100905971885)) (lf 15101304993) (lf 3227907)) (node (node (lf 123708011454617) (lf 9371846805035894243374) (lf 123708011454617) (lf 123708011454617)) (lf 97926681115941660810297348) (lf 16040943843) (lf 3162443))) (node (node (node (lf 4764803079) (lf 878307491728326696) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 84671522357256) (lf 3288703017) (lf 3288703017)) (lf 1531287651155091524) (lf 16443547829)) (node (node (lf 954848893111255172) (lf 1035953271707844708) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 130854501072956) (lf 16711622837) (lf 16711622837)) (lf 68725718556701) (lf 115457138711704186634747966)) (node (node (lf 14832607389) (lf 9150485866255372320796) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 9445624786226239815748) (lf 12953575583) (lf 12953575583)) (lf 1099008066820260036) (lf 3424537)) (node (node (lf 6912598055) (lf 8486529204579442917448) (lf 6912598055) (lf 6912598055)) (lf 8486466154191170060422) (lf 1067481769849749676) (lf 3195229))) (node (node (node (lf 9740205143286557491204) (lf 1116999921649516590) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 797232803100295312) (lf 891787498379329544) (lf 797232803100295312) (lf 797232803100295312)) (lf 14967038163) (lf 2056315)) (node (node (lf 1253401) (lf 954848892573876252) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 14898937936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69825498701855) (lf 70927023841377)) (node (node (lf 122606352326799) (lf 9297942726354516951070) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228420168508112928) (lf 1153043558988234832) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1108016365720846502) (lf 3440941)) (node (node (lf 335881) (lf 9298276029010826690656) (lf 335881) (lf 335881)) (lf 13490495625) (lf 909421) (lf 3424627))) (node (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 103364428267546) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15101239449) (lf 70926889492541)) (node (node (lf 1515673) (lf 1135012668878323776) (lf 1515673) (lf 1515673)) (node (lf 106115557187765) (lf 891790796914212878) (lf 106115557187765) (lf 106115557187765)) (lf 53332690051105) (lf 141304359002361)) (node (node (lf 35736342749209) (lf 9150485872852442087464) (lf 35736342749209) (lf 35736342749209)) (lf 7121298999747529801888) (lf 8120999977) (lf 3178813)) (node (node (lf 1417261) (lf 1466448) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 1007733) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 1135014318682636312) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 990899676335603763) (lf 131404458762415) (lf 131404458762415)) (lf 6510223433) (lf 8389566517)) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 108863462883376) (lf 3825639465) (lf 3825639465)) (lf 16846135515) (lf 139104664527069)) (node (node (lf 33537319477275) (lf 8486258964412544385052) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 7305793455477668479024) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15504023779) (lf 3383707)) (node (node (lf 8265006124671624741008) (lf 9371846808334429126708) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7822338331541218279556) (lf 2056427) (lf 3178833))) (node (node (node (lf 9597689991) (lf 1035935127954047016) (lf 9597689991) (lf 9597689991)) (node (lf 97318524526761) (lf 107761266884616) (lf 97318524526761) (lf 97318524526761)) (lf 14832804037) (lf 974951)) (node (node (lf 954862087519273092) (lf 1117019164512288870) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622825) (lf 120959433146436) (lf 16711622825) (lf 16711622825)) (lf 139103053766813) (lf 141304358985919)) (node (node (lf 52229017165851) (lf 9298113862040845713436) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 1071964470836330564) (lf 17114325179) (lf 17114325179)) (lf 1099008066820260036) (lf 3244315)) (node (node (lf 15503532199) (lf 9150620998433449492552) (lf 15503532199) (lf 15503532199)) (lf 4899528773) (lf 1957999) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 900827139937992756) (lf 92919001391241) (lf 92919001391241)) (node (lf 434227) (lf 8707854069482969071624) (lf 434227) (lf 434227)) (lf 14430036119) (lf 8523833403)) (node (node (lf 1261038683667218440) (lf 1134992877669023772) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311931) (lf 122060555403356) (lf 68723839311931) (lf 68723839311931)) (lf 105785658228184424664121374) (lf 70927023808577)) (node (node (lf 105014032031887) (lf 9298194927933650157598) (lf 105014032031887) (lf 105014032031887)) (lf 106115691323553) (lf 843877) (lf 3375413)) (node (node (lf 828759099802173576) (lf 9372081023002843512934) (lf 828759099802173576) (lf 828759099802173576)) (lf 1695949) (lf 909393) (lf 3408249))) (node (node (node (lf 81605370723245044522893318) (lf 1135014321366990912) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515699) (lf 122056126218266) (lf 1515699) (lf 1515699)) (lf 16711950537) (lf 114852675792889672658288700)) (node (node (lf 1269787) (lf 1135017066924834888) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 8781713106670514438158) (lf 103916399665325) (lf 103916399665325)) (lf 70925010313297) (lf 141304358772929)) (node (node (lf 53330676293661) (lf 9371900844932887904296) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933327044768) (lf 598057) (lf 3522881)) (node (node (lf 1351139265865973805) (lf 16577708126) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 6376005711) (lf 2023669) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 109964250185800) (lf 548871) (lf 548871)) (node (lf 129754989985965) (lf 17181335680) (lf 129754989985965) (lf 129754989985965)) (lf 5302181903) (lf 2023651)) (node (node (lf 927837191354318991) (lf 1035937878545055816) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564851) (lf 103364830920736) (lf 1564851) (lf 1564851)) (lf 1008923978503880856) (lf 141304224768221)) (node (node (lf 85232590957988797898440714) (lf 1135030261064368224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557138605) (lf 8707655924293503942688) (lf 106115557138605) (lf 106115557138605)) (lf 15101321437) (lf 1157564759124410592)) (node (node (lf 106113677910169) (lf 8412616112101741101100) (lf 106113677910169) (lf 106113677910169)) (lf 1630403) (lf 8255283307) (lf 3260741))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1071964475467087940) (lf 131403384938639) (lf 131403384938639)) (lf 8043744303020015894674) (lf 16712114405)) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 130853695766576) (lf 8120705081) (lf 8120705081)) (lf 14698569883) (lf 9445872513900345131196)) (node (node (lf 103914654638235) (lf 9150368772665060474908) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341807) (lf 1071953475720052784) (lf 4228341807) (lf 4228341807)) (lf 7852630117) (lf 3162383)) (node (node (lf 3557138473) (lf 9371846814931498893376) (lf 3557138473) (lf 3557138473)) (lf 56630687899719) (lf 68726792429613) (lf 3375445))) (node (node (node (lf 11208351879) (lf 878304193461829676) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783057) (lf 129751499767816) (lf 106114751783057) (lf 106114751783057)) (lf 2007253) (lf 2023639)) (node (node (lf 10671562903) (lf 1144052856904466556) (lf 10671562903) (lf 10671562903)) (node (lf 12819341499) (lf 13288210502) (lf 12819341499) (lf 12819341499)) (lf 9298167940976811344028) (lf 9445881521099734106334)) (node (node (lf 88521357615255) (lf 9298185919634883772444) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222010401) (lf 8781713136357328388164) (lf 35738222010401) (lf 35738222010401)) (lf 7449927751) (lf 3277089)) (node (node (lf 15503515783) (lf 9298185950421209350228) (lf 15503515783) (lf 15503515783)) (lf 5436416069) (lf 140203773452463) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 900827140340645946) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1532083) (lf 9530114062) (lf 1532083) (lf 1532083)) (lf 15101255881) (lf 17114816747)) (node (node (lf 1253527) (lf 900812294115098664) (lf 1253527) (lf 1253527)) (node (lf 35738221977645) (lf 130856782774366) (lf 35738221977645) (lf 35738221977645)) (lf 9371954918371161194654) (lf 8658067553)) (node (node (lf 8191075032088930599054) (lf 9297942731852075089960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557105825) (lf 843849) (lf 3359031)) (node (node (lf 101166882300040) (lf 16577200160) (lf 101166882300040) (lf 101166882300040)) (lf 1794255) (lf 892977) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 136352529252472) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 882808893070671932) (lf 11879702695) (lf 11879702695)) (lf 14966972615) (lf 9224480056518695862450)) (node (node (lf 97317584773263) (lf 1144024264971190339) (lf 97317584773263) (lf 97317584773263)) (node (lf 1564823) (lf 120957017227296) (lf 1564823) (lf 1564823)) (lf 1794139) (lf 139105067049149)) (node (node (lf 102815008776339) (lf 9298023787849274884120) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472877) (lf 990879885126402080) (lf 139101174472877) (lf 139101174472877)) (lf 15101321377) (lf 1157564758855778496)) (node (node (lf 123705863938193) (lf 8486529189186280128556) (lf 123705863938193) (lf 123705863938193)) (lf 55531042054213) (lf 15906726115) (lf 3211591))) (node (node (node (lf 1613957) (lf 1144021518340046878) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 135805658841168) (lf 3288719405) (lf 3288719405)) (lf 12544308438262509879364) (lf 16980549845)) (node (node (lf 14295670937) (lf 1117015865977405536) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 120958896275516) (lf 12953526453) (lf 12953526453)) (lf 68725987057749) (lf 9445872510601273245884)) (node (node (lf 12684894365) (lf 9150422815860589019164) (lf 12684894365) (lf 12684894365)) (node (lf 8523341871) (lf 8191246189211708604484) (lf 8523341871) (lf 8523341871)) (lf 7315693637) (lf 3326223)) (node (node (lf 10773348927599102148612) (lf 9371900862525073948744) (lf 10773348927599102148612) (lf 10773348927599102148612)) (lf 8486466157489772093634) (lf 139104127393965) (lf 3408215))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 106114751733905) (lf 7305793433487435923464) (lf 106114751733905) (lf 106114751733905)) (lf 52232641372183) (lf 16712114361)) (node (node (lf 14429708439) (lf 837755302262030364) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 130855172161606) (lf 12819325083) (lf 12819325083)) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 9372062967922403770396) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228421268288241696) (lf 999920069864292432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 127008828350631) (lf 3227941)) (node (node (lf 3288670217) (lf 9372062998708729348180) (lf 3288670217) (lf 3288670217)) (lf 13490512069) (lf 1144045712696787118) (lf 3285391))) (node (node (node (lf 7379454317793767399556) (lf 900827140743299136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11363716799950966136882) (lf 130851414065166) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16711868569) (lf 9372081034554964132026)) (node (node (lf 1319065) (lf 864790094165835828) (lf 1319065) (lf 1319065)) (node (lf 68723570810925) (lf 140753461313646) (lf 68723570810925) (lf 68723570810925)) (lf 1843297) (lf 8658034753)) (node (node (lf 8191210140077751713934) (lf 8265042157312772997160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197695665) (lf 827465) (lf 3359035)) (node (node (lf 128655344124076) (lf 16577495108) (lf 128655344124076) (lf 128655344124076)) (lf 1925339) (lf 1056817) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 1112497972765573188) (lf 97318524477583) (lf 97318524477583)) (lf 14966972559) (lf 8121131061)) (node (node (lf 96767761850510) (lf 1026937276360065108) (lf 96767761850510) (lf 96767761850510)) (node (lf 2023575) (lf 140748226822176) (lf 2023575) (lf 2023575)) (lf 6376087579) (lf 141304224653533)) (node (node (lf 981886983818403986) (lf 6862945485923151052828) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905971869) (lf 9445723845626832846880) (lf 139100905971869) (lf 139100905971869)) (lf 17248821409) (lf 3318163)) (node (node (lf 123708011454609) (lf 9150539919346505515054) (lf 123708011454609) (lf 123708011454609)) (lf 11953940565910645915652) (lf 16846282987) (lf 3195211))) (node (node (node (lf 1543626759) (lf 900827139132686376) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 87970057289736) (lf 4362477613) (lf 4362477613)) (lf 14832804051) (lf 16443416757)) (node (node (lf 954862087519273106) (lf 1117018065000661092) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526441) (lf 140750105870396) (lf 12953526441) (lf 12953526441)) (lf 12839366271999406669852) (lf 115457138711704186634616894)) (node (node (lf 990895282853224602) (lf 9371846795140289593372) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114341567) (lf 990899676335702084) (lf 17114341567) (lf 17114341567)) (lf 134156258156770) (lf 3490073)) (node (node (lf 11342766243) (lf 9150611991234194735176) (lf 11342766243) (lf 11342766243)) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 3277149))) (node (node (node (lf 9740205152082650513412) (lf 1144021519413788718) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 864788446912544912) (lf 8117459179931387346952) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430134471) (lf 8523849851)) (node (node (lf 18143619768329) (lf 1008892088102420508) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548349) (lf 15838576720) (lf 1548349) (lf 1548349)) (lf 69825364418591) (lf 70927023841345)) (node (node (lf 122608365609119) (lf 8412616104405159706654) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691421873) (lf 9445732885811436437596) (lf 106115691421873) (lf 106115691421873)) (lf 1108012517094375590) (lf 3359023)) (node (node (lf 3288670217) (lf 9372081019704308629600) (lf 3288670217) (lf 3288670217)) (lf 110514207752328) (lf 7449976913) (lf 3539315))) (node (node (node (lf 9961593097067773902854) (lf 1026927930309902400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516153) (lf 107762474844186) (lf 516153) (lf 516153)) (lf 16711852233) (lf 70926889361469)) (node (node (lf 101715631349897) (lf 1008916277358231624) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187757) (lf 8191246159524894654478) (lf 106115557187757) (lf 106115557187757)) (lf 70925010329681) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 9371846801737359360040) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545776) (lf 6778593321) (lf 3350935)) (node (node (lf 4094042157) (lf 974928) (lf 4094042157) (lf 4094042157)) (lf 15906611405) (lf 958547) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 990899682174271556) (lf 131403519221903) (lf 131403519221903)) (lf 1513262256791076936) (lf 7852564565)) (node (node (lf 1237139) (lf 1144030866671910996) (lf 1237139) (lf 1237139)) (node (lf 3825639449) (lf 11811815472) (lf 3825639449) (lf 3825639449)) (lf 14832853147) (lf 139104664527037)) (node (node (lf 51129505521691) (lf 9150341751067296202780) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 882802289357127728) (lf 4362592315) (lf 4362592315)) (lf 15369789603) (lf 3178761)) (node (node (lf 8265006124671490523280) (lf 9371846811632964010042) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8412634141899923931268) (lf 1941613) (lf 3211601))) (node (node (node (lf 10134560903) (lf 1116999921246863400) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 108860778528776) (lf 106114751783085) (lf 106114751783085)) (lf 16443482325) (lf 974935)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 122058944790596) (lf 16711622809) (lf 16711622809)) (lf 139103322218653) (lf 141304358887647)) (node (node (lf 18144022421519) (lf 8412724189696705167388) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 8707854102468317904964) (lf 12819226783) (lf 12819226783)) (lf 134156258156740) (lf 3277083)) (node (node (lf 11745419427) (lf 9371981927318366765128) (lf 11745419427) (lf 11745419427)) (lf 40136939708425) (lf 8523735143) (lf 3277151))) (node (node (node (lf 110511187435657) (lf 1008913530995081268) (lf 110511187435657) (lf 110511187435657)) (node (lf 483379) (lf 87970459942926) (lf 483379) (lf 483379)) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 10330428900450345598984) (lf 756691608480841758) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 129757136912476) (lf 33539064504365) (lf 33539064504365)) (lf 140202833862815) (lf 8658083937)) (node (node (lf 122606218076303) (lf 9372080983420424912926) (lf 122606218076303) (lf 122606218076303)) (lf 141300197744817) (lf 8121016421) (lf 3391797)) (node (node (lf 101166882300070) (lf 9372081032898448162936) (lf 101166882300070) (lf 101166882300070)) (lf 1679555) (lf 909361) (lf 3424633))) (node (node (node (lf 96217938927759) (lf 1144021520621748288) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564857) (lf 129752707727386) (lf 1564857) (lf 1564857)) (lf 15101141145) (lf 114852675792889672121417788)) (node (node (lf 32437673631771) (lf 1144024266179592264) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665309) (lf 999883785980477466) (lf 103916399665309) (lf 103916399665309)) (lf 53332555735073) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 8486529186987256873000) (lf 53330676293657) (lf 53330676293657)) (lf 9445602263833815416992) (lf 8120770601) (lf 3547567)) (node (node (lf 12685025453) (lf 15839158380) (lf 12685025453) (lf 12685025453)) (lf 7449747535) (lf 2056437) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p19031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc5e646b7881e1e121c8c38107210e561c08394872f0e041cb439387020e4a228c63f08a1192e31f8b688c7318e432544538c7e114a31dc63b0d6d1ad631d86b4821301cc084410780e6041a082c07302090eae1c183aa820701cc081407b80e201ea03ec07100f901de038807687530e0c1d44795863e2d623bfc41517e51dce3bf87728eef1f843ca427b8fc209ea3a0c7770e811cbe3bb872e8ed71fa43b5474d8fd21d323d5c7c90f551e663f787ec8ee31fbc3b847578ff21d5a006c7d900191e463ec87908e2b1f9c38a47138fce1c4a3cbc7e70f7517ee3eb85fa8f2b1f542fd43db8f320f6a3b5c79707b51c563ca83da84f71dac13d400d8e2a0032389c71300192dbe203807116dd3136016839e97b70e145ed4bd7865e2f5a5e1c64517852e363228b8c97130f2c5c443b7870e0eda1d7c387075d2436153890c8d9f190c36746c98c861b22213c389084d0e761c2839c8d9b190c36645578c8a155a5afc64516bd156e322855a8aa719142a94b5b8c8a2d6a2aac6450aa915663228558876b0e1c1da43b1870e0ec21cdc38507350e8e1c283a287430e141d0439f870a0e7a22fc64708bd089e20c82269897023c3e7c04908262dc23dfc7cf0f7d3126048804301d600ac623c3d300cd31163c18720972314545c84c4388220fc2603c49d180d2e061c383cf170131060a3829897230fcc5c84c3f87ba0f9c262405b870a016a61ec4191877087c2e64be788322f9a61cc0f9033d30de01683f3070a10f41ea839c986b0db46184c338cca07c2618c03f00820a62392c7770e4930be1c28b808d5f04a4357406f83aa2dd2036c06d001e01ba616c599042a07b23e9c67909711da613d85fb0fa61da2113c047044e021260bc2af057202ca0acc1590531301e24d860e9807305c546476d84f61dfc3b64aaf8e1a300c387473b8fd21cea543c59b180d29d65438a75023e2aba615c38907e12d961338b648db721d443f86db10f51ede3db87cf0f0d29f656e812114f930a633486a6984f00f4015806485ab099c19d82d49847308c08e812314f530961128b6298472a3c0908a72984318242cb85570ba5307e28084b8983b099c16a4c1b8b3207ba60cc1d716e9305e08e8a7880b711241d1405980b6000402c4c1586861a9a609c38b0b360fc2608c59d0b36183a5fbc6bf17ed132628984c88e931ddc3a44c0f8b2e16543074c0d8692060a605c4490999302615783748fa30e1401683d5073d1ea63e887a8980f06940f94c058d7e173a601c6250d5930061c5860e97ff0ae41ba47478f9e1d1a5fec20703dd1ed63f487b497f716642e74bf98b320fc25fbc50d09d12fd601e809a97e7126435f850909d12fc605086ae97df00f4045808297db16640f94beb8c8e190c2714be9811e2f9e10f808497cb073c02b473f816a0c2405c46958f9e1cfa344c6890d2a183a5f1c04307a2079a5f0c0ef17bf111405a437181de1114050802f01690d861b0837105312f76135826900452f2e1128084970300bc1f98bca89d70fdc5c0414f829e054c14c44e789d60f9c2734ba787d20fbc27246cb8c860cf45d346a78c861b2a181c3030cca1a9a5edc02d07aa0e825ecc2bd03c92f5e32b863b0da6170c35a416f850609fc0b7479b8f360f6a5eac7830f3d2f4e19b83768e471f6439147cd8fd21f32162c25f01fe0b125e8c25f05892f3e3bc87f78ff21fda329c641057a194a5e6c497028a040a3c1c7e90f052f2e21e839c97931e443ec872a978f013c06f4bc581e6019a3b0c7e10ec11dbe3fc876e978706f42ab4bc189da14625dfc0c50842114a5d5cbab04dd2ef63208652977703e40334ba38c822e8a5dcc0ef01651d9632082bd17451c6e38d876484df097413746c78c86197c3634bb78fde1ea25dacbb501b92ea63228ba88fbf1f843ef4bb58e321f8a0b5c75f0fb9059e0b3828f02d51df638d877c97672e9406f47358fc21cd25d8c6410c4e2ea41408652975f190431582b50ca52eae5d580da8fa31fbc399471d8e3a1f442fd4bad8f5a1cc25d5c75f0e652ea628e85568ebf1fbc3af4ba78cd61b2a3b3c71d0ece09ea5d2c7350fc21dea5d1c6250ca52e863068298973f197c307473781a60a6238cc7190e6d2e7613386430cd6183a13ac26504e92e6e079806a97330c9c32d82c384be0b0a3d6c7f90f592e5e28a80ef0262067a357c49f02291aae35785ff0d552e5631686ad0a7f182429b45398c8a0704291855486ff14e4300853e86f70dfc13f837a972709fc14681e2972311242624b8f814204523e5c6330a690dbe1b7835f05311e1622c83b08e2f1c5c3e543b38fb21e120f3c387076507860f0828103cd2e360e2851d0aa92dd61e28b74971708542e64b89870214a40138392970f1f3c3db4b85870214bc0148392970700940ea80569703164c1f84b7f8b1a0fc25bec0eb01651f063c487538f821d4a5bdc4a10c1d2de625283f096ef00a40e783bf16eb00d402b407980e201e25b9c02903a214b40d64b71842602123e9c7ef0fa51e363f3878c96df00ec03c47278fce1c9a5b6c0e905311ce63f3873896d71cec3f487288e9f1f643a747c78f921f1a5b4c42108a12d9e32281bd05312d9619e866b05a92d8e20c808896c3190c2e38b5f838a156a5aec55d0ae2260a5adc1bd0aa92d6614d82d90699243614d82a51219) (ReplayFast.packedGroup 6 0xec215cc2b906f1232646d88d90aea23226b2c3cf0735358e126837a98e700a46394d55880e0ea2076c14501d9234e46988d5071e2362632c6150c7125d66aa89750aca25ca02bc03318ca015a4c4c9870ada26226b0c4d30f5d01561e4802700a9357e20080789abb1a6c26347e18e721c9c20587e09a9b191c32084888197032c0114a51880201ea527ca4f1a9a29441de8a549a9b0f2c1e28b2a949f0f1c1e083cd149d352e6a68d4a9ab70fbc1f085b09ab31874178826f0d061c6c3fa4d578ede1faa6aac57b0ad226f24c1c5670af215f44c14d538c8a190c2e44d518066015a6a7c441098d35362bc857d0ade26026a5cd4b0ae215ec4db4d4b92ea15b44b840d38022003c0694d49827213926a3c0490d6d35163ec810296b30dcc5ac4d4388c60ec2266c03b0755131e26383e109991ace35984dc875300ec1d44d418b2607c25f7c41917dd34fe28b836b033d1ede1c887b7096d3246075802b06ba0d9c1b68bcd1862027c6484d3d8776344a648c091192134ee01a83a88b77028416481168b6716cc1f185ba8bef06e40ef445181860a7c06d87310e661eb43af84510bee09ba0dfc02317ba06fc14c4663818205dc06f46618cc2198c1f84c5f805e0f3c62f4d39865e1ad20a9c22902a6021a69bc3bb083d34d632e8bd09a670cc460e4d3183220c241bc4d2f8092104c04246578cae1ad2696c61b054a0bac1374d2b8c62199460e827f04e90d3e191834e85ab042c16a4d298b1a16da693c65f0d4d33ee0388145092e33ec03b4d25893210541f84d0d8a263432691c5830ce216da690c4270b1d347e1f48ba709c60d0c3644cdd99ba2e3a68ec08f02aa067268dc50918cd10fe21b843f0b1d319e20a8c6698cb319438f4d19892a12da041c41702aa020a12dc37304b51e9639787a49a2f1e7439380ec9a2b04ec03b4d1389fe107a688c7250f49343e35f84e69a1b1a5c2614d0b8f221e82684c4950ed5341e0aa87ee9a0b18dc30747598e4e1d62681c72719d9340600b806a99ff12940b64cfd8b1a173a67dc72f0f3533e631a827499ef03d405a4cf587261e243c587530e4a06b4002805699cf009c6734cf3993a13623e0c7c1035933c6392805696ef0efc0138b770a5e31622cec4a30b3933be25184a119b133b601d840700ed33ae22e83b099d32ebc2444ce78f0631ca669c44519a5339626c844b0761082e105807a99c7010c1c383d30d6d338603e820903dd337e22c8555076d0cf6335833d0d91337619d811699b712a42538cd98a6214cc3074cd78e3e1e345df4cd58e5e1ee22cec59d07e1334e1e7839c999b141c2614b71807a2dc265ec02d070a0fd4626839d0a623284666844281f703ec65e4cd18c5a14da667c49909d51026204871482c305840b1829896db13d45b64ccd89520fc25b8c08d16e101660ea8058999709fc0b44cc9827a125c0814cc78a26130a022c045008e0a620acc15d02b11ebe210845108622edc3d74cc5805e317e1fa8c5e89271db43d884510c96124c25b4cc3892a04ec6318102998303d4073829898570e1c6154cbf8e8e1cb25cdc02b173532f607282989977013414c4cb98816050c03b4cb7814232d6015844101e602d2659c455084d2de62c68b78996300cc02a4caf8b322de2656c20f03d932ae205814500f518de0598637016932a633282d4994f055420b8bee8117022c01e8bcb88322f2a652c441016d2fa620c8be88b1f16442c7860e979b02cc5e680b499470eac10485410b9932862c8858f0885301e603860f0b220fc264fc573123d32763b587bc99370e141fa83f098e310146384c9988ae109a5efc02f17bd325e10085b4992b102c64a4c2b8b1a310a05ec3ab17922dba05bc0bd002202da2d5c593040207b21ccc3f50a6214cc1cc8c07099616ac1f8469d87ee16c4345c69d0d16301c615860e97c300bc5f04c95828a01da643c39f073a321c1f84bbb80562eea649c3bd191131a60168c6899231f5c0324c8f8d22183a646c3f719171a5c2d84c898a5a0e4a643c4a30a62110a642c7110e1e1b3e32f86ce99070cf433586ce977f10145df4c8187ba0fa42da4c7f8106011414c43a3888a0e8a63ec58d0b6931ee34a83da888710e4221860e96db124425b40f781ee2db263cc3b9177531c629683bd18e131de3c6878098eb11740694c738a5a0f2c1c94c718726151c3c0878d075531be19c8c1c98db0fd429985b90c5e0e8a074c3730a22095c12d82110fae03a40a88c5298d70fd462dc02d088a316a634c3d10086019a633c6bf09c519b633682d498cb1c9c03b4c638d2a1cb403b4c61851a077a5bcc41516f1317e222839c98bb082403c4c5b87aa0e725b5cb6b00f91cf60218022820f11641d7400d83da07bc0d082c1001a1cf40834c59988a0e4a62bc635056609d262ac0f900d9314e1b98091033931460928b8e989f12443cd4c39892a041261ac471033d1ffe3b987fe984300bc1d143d987b212e23f3c1250fcd302e313851d0a6d2fce07487d68ffb09ec3fe4bcd8c6e09d25dfc54707552da61ae8c3480b70fcc017805a96b3024461c40ed806601da071c0e301da0a623fcc41107611fbe047821f0832021a3f6c3f318151fa6209804901111f9e05080b48fc305143c287d9800601da3ebc1d903b60a623eac4130092020a3e4c60518411eee31f8bbe8f0b)) (q (ReplayFast.packedGroup 6 0x353a0cfc0f9025e067a720c6410c861c3a6c9c4110e221c3432886c119760ec46c981e68d6f32ec35b4c438272314a60ac3871886173c692849d182938fe07a84470919307e3398c1e9b7f13d46df4bd983722f6271ec12d098d357609a8d5c9c77145c3864769863e1da26a7c5151a9d38e607785150262131c0cd8da1016d389607784411c4938de0ac87e89a1f143468740d388b6034a71ac62d0a7938ce3c6806c826704cc2634e31855e0a62717c52d0f812ca62ee8b289c5b09c405b4e2b882e05540444e29889604e46ee47c996ca1f22713c6470c86139a712c1310169388e3cf878319113886320848a9c3f367c05b4e1d813e008a202c585080a1daa051c43b0145386e10485ca9b231a1c3498d909967130c3d8c4630e0d028e0518cb284bf097c3d84e1999ce1c8270bc04908b20eda708c4210ed1363620c86430c8a08946c64e079c22381a70ac26b04ca02e2709c6bf1c2532260148c889c2714343874e118bca383e2f88aa481cb00ac072809f0169383601e8c249c1736ec5514c0d8256045a087c0c70531032604283e507d2105c01181f301020324087416b82d60a82385c4e10e1508a608e8c0c82c7058c11487e88c1b104c3064e09878e0ef451544b7892a047c25b4cf3892213d46794c7f894a31fa703cad70bce2a7a087c33b021e05a2702c3c71c0929561de83cb14a938161de8ac69c0735cc53c4e018a0237fe1a581829bfb0e1c1eb88069bf70f841f785b68c1b19143238049076d0336047821f1bce054c2c684190b9e033412b860d06e61a9a64bc593192d2c6627884fd163137e632283b69bef08146cc4c0787ee301a6fac3f70b620fbc2614de387ba378a6f9c417043e16346024df197aa36ea6f7c49509222bfa09ec497027a04126f6c593042607ba6f5c593042635da6f4c26b04ce045a5abc4f90a062d5a637c1f118de07b26f3c41702aa021a6f2c417011131fe05081188c130f741f485b884ab17fc304853a829f053c63f40cd843e10642c68c3d17ce173c12a8257010e03341a182b716cd372e32380cf0531349e34c8d269b3b0abc6ce4da786de094a6d2c62d0a75052e048814a807f024401f47c180521f0267dc40b19f5330e08f8cc28d8f1b1c6d34d7d8c4636925d9c175176534f62058d7c99bf0fec69e4c71805231c266bc40f19bd260e08f8cd692eb260c4ba4d31855e34c215ec2bd0bed324e0148c929b5b080c6e54d2b866a36b23b6c02b0ed9133620384cc8c770cac31d4301860234aa69ac32b1a69054e20c8152996712846594cd3805e334a6d0c30b1b41378e1f485b69b330fdc6cc4bbf877a2efa5eacbd5072532de0968cb69bc3031c0b64ddf881e0e1c6674ddd892213626edc3c71911376627986b29baf0f1c6e946b7870e1ada0a5c02b177603ac092803f16d2052a6eac2151aed374e6e18dd18f3e1e0c6444dcf805603ac3f34dcd8a3a2d6a666c40b028a318a285c50b098931361e98b9a97e304b45f84bf387a2313207bc49d19b1015601a805480db0fec1e18d7080831264666403f807e019c5f98068807f010401f80f70fae01b26e5c593058e07ba6e4c0fb00d52e163c18b849b8f174426e4dc58152008a6e1c3fd09e2107a6ddc3fd1b7537060198cb89b7f124425c4c01871230026d9c0491ad92e462008db289bf137c35343a3805e0e8a094c49f02522e426dec59303d933962058ce49a2f00b41e8839c8cdb100468b8d128223044433647c18f820e4a6ddc4f9083d36160a1840b09ea12446c24db988b2121a6dbc4011a2536d620580769b6731740f64cf199e21e2a204c491081136c61e28bbe9b5f00f40468be68f931f2460e4dad830e0ae22e8c32b0cba0b0c3ff86b48b9717441f485ca9b5702840894da98a760fd429b44e588b613926d3c6cd0d960cdc18d4c238cb619f2310c62104dd29d66118a7484f3134c13c4da58962359a5d9c0c1054a2ecc1a74da38c3a09ba6d0c2af1b3f18c413a42a18c2e0a825e7c7f70d692e965e7834e81b32e9406c463b8cba18ea6cec33506f1328e2038ca29b371a642db4d998d4616da5e9c2bb0df62f4a5e2c02b1789365e31386529b0b361426c4d958e5e1f0a6c7c6931b1d1a86350860e8b7704ac2dd4d9388ba154414c40ed881603b26c8c60f181e0e2c6924d8f8d0e183a6c6c5990ba5041e20781069ad711646b54c55812231526c5c3ed0045309e0798c269a8f0e1c6a34037806e04fc03b4c13803214e40f3406f804a01ba2acc5530ab218245438c13051a129460e4d898086079a6c3c51d0aa536163e1872f00ed335e24a813b0209066601a83c519ae2dd20a5c14b0331360e00181029b03048c6064d7f894a2fde20a8bf68edb027c07280b884bf097c194876c9afb050c02b4d7b883201246bcc54d03cd35de16481ee8753101c1d44d758b1a0fdc6928c2907e1328e01d87270f1a328c03c4d73892a047c08147d3824613d424887d29a93009c1e4839099cb12443cb872709ea32e40a1803119c90ea63c6872700760ea403b844b1a9135c601a83aa9adf029c2134d6d870e0f3c35b4d0d893210d61fb8d0c81b70a7c06d4279818a192a070c4af0c3610d206cc0e104f20362150c2a10c7132ee0258cba856b18ac15a82749ad7126420784e29ad3007400980b89acf10842184c43870e310a46dc0490826) (ReplayFast.packedGroup 6 0x1f026e5c02503aa386267dccfb1b6935563978dc096eb15a45ba4bf58286082a5c9c4010f020ecc393878d0f422dfe6768d5509a6107a5b4c6cb0b95148610a8c1a836f06dc011440f881e35b41e78bf5009a148408340d388322dfa033c0f918aa076c0ec806702ae05446e58e210fad019e62a80f90122389c0ce8b6906ba019c06987d68f9b164c0f74053804a014a29fc5ff0a7d0f663da87cd07b1257e69880b892ab25542e1895e84b32e4c12c49818ad2260271cc57b0aca15b44bf4e2b851a09fc0ee4e19828a015a285c4410a1537ae2c68415193537965d7848c9bab0ea46abc3ef19452e3670c8d508d9f196c33d8d5717a119fe1588d9e8b8f19fc2fa868286ab171c5c6434186821b3a1a8c35504ee0d426dacdbb0f4a32e2697c0491a5e38ac04d4d91805a0f44021806a919f0b8c467434f854a0d3a180c3850601353e3278e3e9a87110471c4b1989fe2c6266ec0a119b923ce19588f2886f126c21b4d41894e37aa622c599188928b625e8a2c801b01cc0064399870a0e6268ec66707e133fe23584ec97ef12940af8bf68fcf00bc07784450fcd33ee000852d1be12f161e98bc49967134c55840bd80761afc20a85cf0b9208242a080bc8e2b102c03887270e2a001c65c49ff844a057c4ff4c8786e638ea2cdc79f0b361e725f2c02517c9082e206820a988b07fc6ea4c43805a0f540334bc9979235524c8c30d05f207c24c7c58519f508ae19f822a930f263c4c3856b1321131624f812d09890b3625482cc89931a5c2644c0599f216c25cbcb9702621cf46d08d4e97eb0e140078c868b371cec39387d88a6f164c2cd85368d5f053435744558a12126463386bf08aa36446594bb999da03e46214b7d882a3472501c7f50cf527fe01e8de48a47070429185568b5304ec67643d987b216a21a7c175069d27c66f185ce93db11dc6a149e5988a32224f0c38507e63492479c65d058523c61fb86971a5123be0198db491cb043450c48cd866e0cc433747598092104c0f3473d826203bc65240eb8056099413580eb1ca91a8e132826b177117860158b7c897b27fc73284bc8b5f105460244bd8be227a2099c6a302650b862c683f71a4909a60468e06824f099c1358127022504367348e710219021e20c8b6317ea021a086c9ed19fe27941a482690b26099c0f9822d050e09f41ba810d1cda025c11284bc821b043467f89e5069209a42c9826703e608246a0822d050e09f41ba8e730b5a0b841128cff097b178450142e199fe08b4132809711de23cc4f081a916de1d6411d410d93e233fc4f283491a82164c116828704fa0dd4472810d0e7a026a086c413070e099c1328e6d11de23c43ea85af05c20fc446684bd021a04da472cd41050e09f41ba828904ca025c73685ad11e61cf40ee88e49ce707d46a04e718406350613482671a8139be1a488489cdb099c13288ef11e20b8c47a48e591ca06a44774cff99fe39a2735c723170539a62f289fe99ff39944f4428b850e0a2c133826b022633fc6f44e6787723312732c26904ce08046a04e6387ee30aa70ac21f083216342e6473d870e09a4135802b0e79234601580f31c29233e30e8c22919b099c13288cf119a0b644684df5879a2e0a606c74303010b3605082cd181937b612087e88a4314842aa4b558c6a183a5a9cb5309ea2d526f5c457086d36961b78c8498f717745b88da48d53084c52c443f8cca1aa2182c1a5060904f624b8c7b027910de0538436886b144c34b83f71bea10fc2d840f7887a144c34b84351bea126c07b4db1806a36c26d7c593193536960468a4098ef08146f54c71814230325b8c02503aa06623fec035177e31dc5c446a1806a31c21a3c1ff1aed08f61a387fc811b023401e8b710d4208f46d78ac297bb0e140168bdc984f08046f646a1807a02343508b7187aa2f12350c23d0bba2aea11ecdaf0d4208f457585e515b11a8611e86098bba175456b451f842616aa180c38b07be0fb42db8da50b6908f65b8838d007a309c0ec8301043608f2180c38d011a309c0ed80f307d200ac01e8081040216ac6f6801d034a0c1419d86a10602182211ec02b07ca2f740ed823d0a3d398627f84f11521397e2f68aee9c3b03e428b8c52983b04d465a451f87ca32046f1862d0a76181c28f8e1d05312f3606783b68d4307bc0858d7717990c063328300860b14ec31a86331ad10c061808c1d060a02ca347c68f0d412d5e27f8b56969f14045a74ba183fe07b2302c605174124ce4998565126931360218c4c9cbb33fc08b4313862602e272dc03b18e110de21b84268fb304ec3ec8d729abb11046ae4d3787f634da619cc3318dd396610085b68a171264098850a9b73143c6dc4e5787de132a72ac125016534160d280c71a09394e09d8d728eaf08446d6420d8eae0832728c6a307ee16e2681c1391a051ace2068497028a1aca70dc5411c35393615a80b8843308647264e4f82562e3a613c08d184d2e2e2cc8b8a9c9b087414c4e4b96de17042664a5983fe2962718c2651c61379e2868c669a3b1afc5fdc21517f529662dd83ef1aed295610987e886db0f1c52a414f87960ef452c4083811e379c10d850f02aa389c0418047082e038c0a7836d1a39392604782131bcd391e0ff8c2c876b010c1da4e458262353a721c6430b9509c613882989c3f03bc09884411c3e))) (q (q (ReplayFast.packedGroup 6 0x232c49085a796ce11fc31d42c38cba0cac3b787f705861ad449485bf0bfa252a193c65b0b4a19ec4a286131275072e13282b300c60b5c17a8309037e0d6c2f487f10fd61f7c3b783270396232c32d857b0586169c49348cb80c61b4423a81bf06120c2c4a6856f12790c9e3f587f704ca0acc031830b05ea0c240df86d106b61bf42f48327124225445b3832b0cba1ad42df894a864f1fac3b782650566018c16b82f5061206fc1ad86fd0bd20c9c3f587f704ca0acc03182f5061206fc368835b0dfa17a45b3847f0c7625244a7832b0b7e195a31dc579126517a6497857b122e2d9c23f892a8b4f17f448e432791e6248a161c32705851566031830b05ae0cac32e81e51a6a18ec35a80fd099e27644aa85fd0b7e2572194c65d0ede1fdc0f28d350c760ca44ad452f80c60d6c18382f5015a02a42898900865303f426789d8837f06fc0318307008e02bc054846f015a120c17a89b5061618d4320830705ea0994496839d150e14f20dfc26500c60c2c18380470c6a190405780a908de0b1405682b3066626f40df42c5870a0e2c1ef892d0a7907e619b86fb06f907ae01d8bbe839f16344f84047815e011a0b2c335066e0d6c47d4047808e0594162806306120c2c47681cf03d612046a541cf815a0b141d083290a5a24fa023c165058a02b41d0806301520ca4183830905ea0c2c159826503f214bc0e780470ab2232c47e88d30b4e047c53f455994ee2b0408f8973119514be031830902ca0c2c46c8903096a24220fcc52f015a018c1848165058a0e84194830b151207e454680f3146e0f2449889ab096a26e2297c0630612059418581950aa907e6549852f1511073e500852f13dd059616280ad0742156449c81cf03f22af2023cdab18e205940ac83e707d6011a0fccad301e6290c1e488f8839f15641948adf01e624e4031855906520c1c4768a430bd22a840fc81cf12c517a61b48ae30bd22b4a49cc2c5015a0e842ac832915be14bc55e44b193aa12c44e648ed80ba093c0f048eb813609a404b48cb91da232c25a88ea920b02b448242c58906018c184830b08fe24e42aa82c4927f14ac56042c5858a02b403180a9060e0d5c2ac82f51203070c4804939858a02b4031830701520bd41ab824f127219144c04939838638c2482c0a903850b161948e0683d7270c16241c3920a068c0e181ea83f307e456f49058346362c0f848fd920a24241c788fc8ab303cc03184c7032a0acc23f848104ca144c6a5891b06ae2d9c2ac491b9c560df2263c06306120c2c05784c6920327ec71848d791ae0df247dccff0a31235e1998dac8653018c18583070b65011e023832891ab075451c455592022352194c28d052a06fc04242c5928e24e4257893e84eb0f7c0db41e586520b12064c2e51845018e159806301920a344bf40c980c6032405782b304ca23ec5ad8b5d052202a413a862b090603cc67c81e50aaa235a13ac06304ea0acc0ef48c99042008a13ac0ab130e018c62b891b04ea23244e3c05f0326026a2aaca870aa9251630a861b129915be1558c648aab155c2b785549237246c2bb8c9e923725142bf891a84eb09d4498498796ba0cd4064811b1b56271a2acc559130d271e4e38063032a0dec3818b5b019202bc15989d294eb03cc0ee49d3823629d44b88bfd19f232324e3c11b16ba0cd406480af056603bc6d58a751b3e131a4e1c9c3096212cc4e349c3938612d44e94901823624046e24a7d94fa2ac25aec0631c752d6e03182b3066625fa4ecc187066a05a24dec333038638c20b2c18702c926de10781a31b1607ca49ac6e5126926d61f181ee93272a544c4cc7b151525ce2d388dc92e30f8c72b494398062ab21dac3b50762104429c4935929a1bb44a1491f870a14d248ec91f0af6159448e491f923e15a44a4492d8b6e37ec6904165866a0592495c92b0ad624b248cc39d185e0f741f08bc091f7190c19b8e308bfb0ccc32281c51c61059608981648adf10442e783ef1932303a2acc55d0ade15b44de41bb8a4a15b40dd4275923215d449a4063856609d430085fd056a33e406485591c620cdc4b981f500c62604290855480c70acc13a8601056a33e412781e312e2018c47d8987930e159c2bc89d8930f26dc2b289b491f715742b788fa92e70cdc15982750c020ad467c89730492078c031898912e2261c2ae8573132525c65ad89710aad25ce19b82b304ea180415a8cf91302155c2aa897188222fea2acc2b3015202b415a8cf9019215640db81c11301044e72e8112838307044b8455980420fb42ac824303e515664c081c507da072601081f2837720fc2b888b681930acc1988cf904ea0ad405680ab0bfa17fc7188d33034625cc71d820f03760f9400d83df07d60fb45c781ed1a56061c1268249019207240b685af0ab106ee0d180a9015a06ec0db81c7130338e45ae898113b138ee159897f81de0dd24b9c2b304ca0e1c65d81ba92e3071c0dd40c98346011c0644901896a12cc48048d791ae25c42b4857d136925c646b89710ace25fa46bc55d0ae215bc4b94217808e085c04048d59b8a235c25788d49b8b237448284b1120d17ae2f58b210bae2c7a2f5c5eb0bb22cf20ddc0ad1b8906de0dd81b6845706e403f822a988f010c07c8c46981b04ec3f08c0c9c470f1c7118db69c4f00046da4e2188c21c1a3e0c52d03aa) (ReplayFast.packedGroup 6 0x158c4bb41b18c9a18ac4ce862513820cd419d89a7133e0afc46740e18c9a189c4dd862b133a18944e080e1134e0bac15f85290b8d038669582d705f21dca031c243132a18ac4ce825d0c4e26ec4e0861b12220a7c137875d0ec61c6c3d687190f561fd4031817508d226cc25780e1096a14a434041759222186c214888d111e26c4243863f0842030c32584531ace13bc28d84030922327426e40638f5a18ac4ce829f04ba18043d284b1137e26cc23489b10c7e1eec03183a50362155a06dcbaf133a0a7c12e80c5064605d406d89af0c5211cc2318653136626c44bb863f09a60ba44e082eb0dd60d3c5d9877b039a09ea174c45105ae0ba416c8937133e130421f40db975e267414f862301b61ccc3af826f1a5a0b9c16c89c11316267c3128765060625dc2d681a91375031606080c5122211bc4d84243857614bc313886b12ee090c2fb486b8ae226ea15fc2bf09022e8c4d986eb138119fe18a867e8ee72e644cf4761856e09241bb423185760dd4199823113290d360c58bfe857b093447f41a7856e09241ba40c986d21b44382870113662704064898b069a26540d382bd12ed032630e82d7061a0bdc49b899f096603243f887611b450d3630e82d70b4a0d3449b82f9133e2e6432d877314050d362598d5886430c841a647ff855e0c1c1ba47fb92ee093c47f416b82d609ba1dbccbb076d1fde314852e808b011404447df803a2fb23d2c63d0f491f262ff852e8f4b06d403147a380c207823b8c2af060e0dda0e2c645038a0a6237ec5c9038a173a1cec3f507391b3e29185570716008a2f4c4f109220ff410f84190bd2137409c808900620eac6858dc28bd31efc2f446c98b322fb45d087c8821f06e4087469f87a615346c443af8c8e19141d74313862602d233ec699040634a232cccef1bd5195e1c2837e8c770cc419981f28c17182c2db46158d0a1a4460044cb8882132a305c68d0d3e3002303c3c90bfb009c67a4221834608846de4059879a01622fdc3fb0786344a2fcc33502d9146e30c86590a3617ea03bc40100ee1e946db45f58f6a1dac69184b880cf0f5428780668bd31e8c6e145e18832303c61d45d1882a1e046ab83a88b4f0894697456f8df61b220f2c65b03c90ea61dd878107660ea43d084ef1a6d15ae0138c591aa10136026855103cd156620a8b8a8aab16346fb453d97da2e845b2453785e20d5a17dc3310e060bec1bc452f85762ef2087c33f021d13862108432898f128c27144b58bea17e421840df8186037a068c3091b39032e06880ca896303040bb80da88eb030c06e446b818610842298bad01b90d5e30d826f0ec61c6c3d587f5086217e433e42c58a7616c2161c2c5058627a2195c3bf1ae10ca60ea8d3c86171614206879a858b17944fa42c39cca28b2159c6bf155d09ae23b84710e2108d64fa81c38bca12f20dfc4f51bb90596132826b0bc102be2b588b6815b08246af40a989c20d0c06786a70c16117a031c32d01821d9a023c063008e06fc0b282c3015a02bc05482350386191c4e38484846b0b0c0318369032602bc1598165037e0c2418582c50c86279c4fd8a090a0208d419484b1096a271211ac235126a2502194c6e50db2275a162c063015a02a40e180468587018c18480ad015202bc1598165008e0c2c2aa89fb038718d418382f5038638c419981ca856705942634275870a0e2c29d42358dda1b9c4a641cb8a6e07ba0e0c66f180105960798165008e070405480ad08fe11d40e58275073a0dfa0e5c2b30382018c02381950396246c1ab8243015a0c1c17a847f02ca11d431a8e310c0e0b0a0b2c06306160c24183819508ea0acc0e581c1046a37ec6f182f502ca0df412187cc8557129463841c188fe02b40e5819508ea06fc023863505660b140e0837d066a0cdc155851d065214f4235891886530acc0e5819500c606fc16281c111ad0b1632289748383018c054826506160c1c023863508ea0d5c2358e31058a07041554327870a0f7c2db853c858707bc29e83e307390aae0df8974846b25c46cc41dd8666091c1be41cb83ba14bc0e582ab096a1bf403183690da2065423a81bf060e0bd416b83270b4a08d419482c312d215ec4d042c38656184c4e782c31a6a27243b885fd0ff62f5c4cb432b8d9e0cac4e7857b12f90ca608f8a84846b08d4117897d12d225942fe85d10b7e25e2193c9610af626320eec06306d211d40238635060e0c2c1598265015a02a407981dd08d60a5416281b685870cac2df8d350ffe195a155c6fd00c60d6c368847505ea0c2c16b82b304ca0b0c4d189d1055625ec5b389cb0b7e1742155c06305ae0c2c23a86d103960b0c17a89a30dfa274419487db037e0aac4e642c380c606fc17a830b05862694193857b12d50c9e031830b05ea0b0c4358369056602b405481b714e90b0e37e806306b606fc18582c313be0c9c71886450aca2772193c063060e0bd448242c383961bf4031835b06d21b4416b82c30fb617440df80630616170c2df83270ade266c2fe89da864f018c18582b3064e26644c281b903ba0174485432784ca17f45b3896685871dbc3fb855885570aac23f86390c2a184c2bf89ac83970994159806306120c1c0df835b039624942bd85a71229072e0e582650566018c16b830b05ea0c240df84750da20d6c37e85e9064e25344a882c30fb6)) (q (ReplayFast.packedGroup 6 0x22da229c38b070e22d45e1883a88a322f42b688b48667015419983850bde17b458f443f897a28621a7c6430cbe3002057c34f015e22121a7c561069d10ce1eb843180be02e21d4c385070e01841eb439f870a0e1c590854716390da61c5838506af189c29d4353890601921a7c55f11110cce1008300864709f43018bbc8627222413cc57b106d09de1f683eb057623341bc4231846222bc37288b084631b9c37688c282eb220c373888a829f053c37086ef1189053e43f86d910f504d606b887d0dca21ea06bc6ef0dd2230a054c6ef115d01560548aed00aa0c02054c0d700aa00846168385158a02a42cf838704ed035e06b80a9070a2aa45628b771495035e1c38ad081530e1c5688135156e035c0a7808d046202a20a7cadb070a2b1406b805507da0084538803b02ea2b8c0a78cde82eb2b6c5388385158a0eec06b803b1b6a2ba409a805507da0f7c0108cb7088230cc020414f8f3a1c9c5c84135829e2a5c56d83fb029e043402a83ed07be0e145628a09077609e457184ff19be1e7c3ce81350f6a1cec3c18727150605d43ec849514e212e413486710b721494014839284f3007c60e40a9955201540a780a9156d04d600a801f01e604ac1668637180102a61bd8e6e80ab04d4571838715a2053c54b82790152005400f832315b6337c18987a101aa03cc391805514950c8e2148279026a2b8c1c38ad11412281c0a78a9701522b6c27f8cdf088e1e7c60087b5059a2a0c0ba8d18826b02a409a80a907160e245048a070d1e0fac1ef84ca86131c9c3c68e4a860715942b4883e84f7157443c40a995b602a406b8303155208042f28aec81af053c54b40a9829e2b6c1f6838500360f941c38ac5152e2b441fd83bb04f6023463d8a4b15de009c5f3821f1ac6022461d85cf0a8202a4036878f0f261e443c187250f4235241c980551a6e344c6dd861f01ae05fc3d7887286072adc0a7822d06920dec04b880485ef2e1439442f1907615ec45b42df85e2212416f885a85e30b6c16c8844838f0fb40e342e999461e720a7c14f04f709ec554414f84f2053c048808f149629c415fc02704bd053e1c28ac515b6053c644838715a209ec554801b0f021e3415f8a71011a2f9c5258db115dd0afe56d814f057d0b561f683df040a182a15fc38715a20fac1f28b9307522ba20a7c385070e0afc0a78b350786294a15fc015003631e215ec385070e293c6fe427b8be22b6a13cc385158909de5688a4b15de1ff4576425f83aa0f2c5c6425d8fae369a121c0c3055a2ed431c423183ee2aa210ec3f3087a35920e7c49f1cc5073610a86c8838f00840f841b387661e8469b41b18bda2aa20d4c6fd175217220c3c4150b9105ee320848482ef19641fa839e82eb2b8c541811f152d036615280d906a505ae02181c70aad043e10e85ae81c30ccc12380c881b70ab430b816a8193064c5ff40c58cca1ab2060c6270a6902fe21084750f5210ca031c0630a5e036c06087011382038405f88ff0192262c2d28ab3155a043c0628976821f093c2f88a988193036c05f88ff01820aec126810f06ea31844bb40c5821e177412381cf161502fe070870513661c044e086d101b60304062891106d203244ce8309060e0bd449b898b133e12cc2d2865b0b8e1fc43f587f30e6a1dbc3e381e5173225644ca8505099e23fc03f80bf02ce09dc07e8bd0817f141426785f9013202fc5e340c9818a032448840e18e0a26cc062891102f624dc0708309133a032614f80c881c31c144d980c5122205dc4ac833511fe1c044e080db01820aec3208375049e093412389771316169455985b3039e2ab408684f915621adc6c38569137d036e16b80c10576036c38089c101c2267417182ef133e262c19882bd06e9038616b82b48183018c29780c5122223fc0c489590182063449b81710e020dac4e080e1056a2672070c29f0c3a0bc45d540c783661d9a062c0e1018a26740738046818b12044d980c712ee0a7406281750e0203244e08bff0c3a1b4414e846f08f626c44d78421095e10c41ab85370f4e0bbc17189370f5a262c4cf827912b206a416a89bb040214fa0bac0c5018e25dc14e848113660aec23d837908de26bc16b89b10c4609bc3b187ab1afa359c49b84af06222702062c0c712ee0a7424089b306660cd4198899512b2267c0d9847b08de03144d789b104f218fc12f40c7818e036e031852e818f0aec06388ff00ba093c7158374818f1c044e080db0c3a1b4424089b308de11ec4d889af084212bc21887ab0fe61a0c46785a5018e267a087c231153103860c988fe81b70b5c17782e305e2262c4cf893704920cc41a640c785ee262a031c627137618ac4ce8629135e18944e0864d018e036c4d3806305ae0bbc171898b133e0cc43b081a912ed036e315899d018e244414f8629135e193412e8627137618944e080db05d634b43ae87630e361eb43d5817508d226cc25786eb06ad031e31489af018e256431289c1090226cc257846f136218440628d60818f1934327862b133a18a44d78611018e03844d38335030e34ac1be82d704de0a743fd40e18c5226bc0638625138218ac4ce862713760a6c1758620818f031c23789b1084218944e08481136612bc3278627137618ac4ce86110c0619043ae87630e361dbc3d587f51afa10bc49b81b101c226540e2810f137e) (q (ReplayFast.packedGroup 6 0xab43ed876f030a0dd414082b7045e07220c2c06907d6008400a801b003e06240c68827119204540c28b6510cd08be1c58389070e0a0c140845f0d7e156a06dc88b00a2077437d88890c26065c1ef83370da2220c1f682d706d609e440a82ad01b61f742db884b0f321694549822f164a13fc2e34279911601440ee86fb04f10b66445805103ba1bec0cb82d904f309e41894195832a01a216cc88b00a21bec24540db85ae1ffc06d885c84f323b403441dd84f2077441b4279911601440cb82790e0d0aee16c82db10ba19fc4254197832e0aec260c88905f70e2c1c385651786221a15dc19704f3018c44383690aba22120cbc83704f222240cb888b00a21be40eec4b10ad2221a0cbc279111201a41f680210dfe01542b088910dc221bc0cb82bb03ba0bec0f943bf87160e1c301862d077e13022b7c2650c62183a29fc2e7108d0d46556853f06a1158e16c8795155a14fe55987790bae2f3a062c0c503e102a605488750dda21ea124c2490a7e21d22afc015003e305a297c28505220dd228dcda10165139636f86d9115d137e317834e89830e2c1c4845103761914258862d173d12d636c86ed116512c61c58387080a154a171c5c305c50a5614a82890c2912161f683df180911ae18683ed07be16dc32b429d853a2102228c303107a15ec45e41c983920c0c41e440587da005400d83e5003e0e1c37e86cf0b910efe5e1838e876b0e2c1c4826516a9090e409887b048621ca1d3c6410c861c221c7c45106f315742b288b686b30e241c380cf08bd0ab6156863886a72ccc1e08b3c867b02bc22988870ae622f2199c0d707120e1c067845f0a1a1c2a06bc0d700a221f217cc051074e231a15ec2bd0666213a15ec5a50b4622e2034c387071601a45e1880d0aca15744078369101501a617c880f057a005400d806885f315ec401406986a601a2172c4d311510b8e2e088c085bb16fc42942d585d60b7442c429d90660bac41a428f8ad222d20e4c57b039109de1f78d1e82cb059464841c1866e0702124c4ef0ac508fe1028d9a8463010c1da41e588221a7a0c2c2e503c903460c280d084570914115404d88220132028c67100a107e62088c14832339046c940bd880e02f209ec0730279052e1ea8cbc826b0e0c20240eb82463802032c0eb0295018e1c583871785014602a86e5026a01541d3805100c60cdc032819106fa0a0415b81c987160e1c181855711790646028880f032204d40cac3ed004205d20c8c051026a0644123880e8323014409a8055074e018c19b806506fa0e1c1c58b61117a0adc1814175849a07b2031c6e5118901460ba8473026a0aec3208065074e0bc4028827706f20a1c19b8c010c4e11f42d0405182ea11f40ba8473026a0e9c1788387032211ac03185a1113e218c6cb8bb108d2120442188c11152207c14e80508323019409a8175057607e432082f1045a0b0c16a8195039211cc118851b032108c60328135057605d400d83e503ba024c04487c909bd072600a801b0afd065623982f11b2e093c0c8c80b100e0e3c4044175826a1fdc02a819102ea019409a82bb074e12140fc8641066e0de411682c305aa146c17880550dce15dc44a4191890611dc02a8191175e1b9c42f419184da121a0c5c483031504d606b8055026a1b9c43a418b88ee02e209ac13501ae11cc438852f05e105360a28a7280cb035c118806506d2157c43b4065846201940c88473003e00540ca80b480cb08c41d383eb07120f941c38065051e0a1c19b8335066207041ac88b310da20bc274862b08be218c45482e319650196032823105760ddc1f68021029a07c417c83ed004212c4260414d80ca08c415d8377061a1dc4260406580ca01541d3848506ba08c415d80150036007c0a6856f0d9a062c4db860483170fac1f2815109c905361f684b5047e0724032c055074e12141b382f107d60e1401080150036007c1c38b650d960cf410a86af029a30b42d58115049a09240c58065077e0f5c0ba44858dce22ca1dfc4850cee19d452e83bf169912165598aad0ce60eec1e48a56846308c437280548463015406b887b0b7208c21d3c055074e12122dcc197101d16ce157833105ea0de20e0c3ed07d60a4419881c0890b1b6436988c2874f1ac402a84850b7211cc2fb846b074e2184178838708d211f424088a7111620741c7829f1172365c5d8884100a222fa235c47304ca16ca1d3c6d300a9014602883a708d517de369889c8b731b4c36f88b08b6719041f683eb002a007c240862b180219bc1988d310169157e29682f0890b1ac406b82f100aa121423988710a5f0da423e8877071e21ba06bc0d706d214bc17880551172157c23e888b071e11cc44e45a1912222ec1c7889e81af035c02a44df8686137a2bfc48100d515de1c788aa890b121443f887d0daa21d22b1c53f0dbe21fa2b0c62506470c8c1a7455f8dd21bcc45845378a6e1b6a09ac13500a914fe37986e1116502a637980a88a6f14dc45986dd115d14de37886e3118914be37480548a370e2c1c280c089970e2c48f44c180aa005400f80b30176065423d8230896b008461643338b422132178c05506660e1425a41bb83760bc225ac5e30bda2cea258c2f503e1121e00a801f0171121624288c70dc622c2242c6eb0dae22ca23ac3ed07be0d5e1c5838506ae16c2237c5770afe) (ReplayFast.packedGroup 6 0xe2c1c284470a760e140238a1901ce111c6008015003601ac178814f09be185459d8405008e0e142ea8b3c829f0f7c023806907da0e142d88b3b057a092c2f580ff808e03fc17841158c6602ba07fc6b90809039e0238385070e285c07383c11435039e02383ed070a0f9432286431aa6221c44885bf1451035e023838503862862023c069008e04540308238818b09145ec405587f634dc68583aa808f031407380ab008e11f40dd404780aa011c06b83a7018a0e2c1c387110e1a193406d85570aa60a2435c8c0081b7036c2ae85711079039e1dc8238818b0da407f838b070a14ec31a863300d2005400f83870865014644d84af1185011e11c8175018a011c073823900d2064c0c68055029e01440ba8707066e0e1c0cb824d061a069c1ba8281175207220cbc3ed07be0e2c1c285b70f95064e023823908f2015400a801f032618cc059855f19f20fb41c58307064d064e11c80c502eb11dc023414f808e01540a788c308ee08e20a7c055008e192407f82b5108207a42ba88b881cf011c239847101fd03465ce81f2808f01a41f6802102ea011c0c9814f066e005400d801f070e2f4c1ba8281056e09d2023c3ed0042005400f80d101ce011c4c880ba832701a40c6801f002a064c05a419580d20fb41ef824d0b6d053e02a806905f2053c38280ff075212c4228418f802a007c05c80d11811053e11c8069070a0e1c0a7818580be0f5a0a7c055029e1c1c17c414f80aa005400f80c9817219041f683eb04ca18ac600866f05ea032206dc28f1075034600a801f0e7d032600a801f1c9903161c58387071e2f0c0dd405580d20e1400a801f070e08e406480c501b6034402a853708ee0f5c5d7843081a3036c06280c9047202a4720829b01a2185423b88d081a3031406480db0152045c06883ed004207c403483ed00420654103411784ce199414840db81b603441888069031a093c15b8e0706f607741ba40db81a20c44034818d01b608b41bd852f029e077408b8614829f01a4068818d0622036c116837b0e02095206dc0d1062201a40c682c301b60dec29787010c2a0952068c0c5019201a41f68021029e02a40ba80c50192053c05483ed004218ec06280c9029e02a40c2822f01a2157c1ba4185818a032411c8015003e01540cb8477090602d20a7c239002a01a41c2801f070e0f5c23b805f0169045e13e82c3045a0dd2068c0d1022a007c65a4115853608e2068c0c5019208e403480d100aa04540c984830a6d045606280c901a204540cd801f002a146a08ac05500d2062412440d1818a032411c806907da0fac1f280d1022a381c3428699022e02a40c484e9029e185432386451aa6061453e8a31104a16fc411414f802a1a8a08bc0150d460a4208ac069070a0e1c04883d681a301a41f5801f1bd2045c08a866503120a4405440c5803e03440a782ad018a0994034818f050e0a141198178850f08e4156847d018a0c5433f8cf90375053e11c847d018a11c423f80c900d2005400f8055016a063c143814e856b0ea403440c5803e0314068c23908fe005423880b4818b03441568631097e0c5c1f68021018a09941f683df0c2a16d41428cf881a30ab425f8069031e08e406483eb07ca015428c847d08ce13b4068814e855b08e423f8015003e11c405c429b870a0e1c1eb425584aa06ea148c6410c4a3002143c30f1ac509e616f88650a7e216212ac38b070a38d2103c319040d032611c80690752095413c80c9037509e600a801b003e0e1c14482758d9e072212ac6250dea0c8a120c12f056908e61c38e05015508de1f583e50d76138a119c06907da008430a866511d6065612081f281ff03fc055801b070e2e6c1b640ff832a02ac1c283871c1203fc0558195070e01a41b6805d002a007c05c81e98c6609d20eec291050e18520cbc4e5096a2312054c0a90e1e01520cac0ab015f0e2c1c3846f015e0cf42298bc30ae620fa0c2c17d11660b94417417d82fa20ac268882882fb135426b88a082f30e2c1c4856e824f08cc19040ff84aa0ed2064c62d069d03064138359110102ae064886f032e220c03483ed07ca1bcc02a80c10e1a224419280ab047208cc11b883710a2212c03181dd03d219fc2e4886710ba08ac32e82bb0536209c35a8179174902ae0cb8883019221bc379805501821c34387862511220c94720838b07120b0c30a86890c1e195433288670ac6217407f888501560d4415d81848157008400a801b003e05f40bf88c90156205207fc625099503060648197110621bc379805507da0f7c07f871106ae03240cb888310de1bcc02a80ff0e220e2c1c280c1110a049c0c2c571106d049e031855d110d03fe07f80c910de065c44186f300aa1bd41df834e81ff065c44180c910de1bcc02a86f511120b0c11c82468193065c44180690042005400d801f0192036c0ca83370dee01540c2826704fa0b0c433837d06ee17cc0c4818d024e282c41380ff1191091e17d8836845f01a434c836b11d506560648891032e220c36f80550e02065418941dd87160e1c2de85bf16be221a0cac6df00aa1c0426040db81b601a20bac24702e9061637b834f00aa18943768888819301a406480db848e0652064c1dd0192214444580510df622241c3838b16c2159444340c985b2222c02881dd0df6222430983370da201a406d80c9102a))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00d804705e2007c01086f50809008600f80150c22006c320804707da0f7c1c280210b62288c07f8c00803f006c320804705e20fb41ef8385003e2d1c51386150b6200861b4801a803f006c1f683df00420d5c0238385003d00861c28047087e006c32082f10c2a007e2ee8b3a802b006c02382f10042005437a870100ba21dc258827a802b006c028804705e2005400f805f00c21bec23b80c880c3008443e801b0c82014402382f107d60f7c1c5838507120e1c23b847d0c9a11b4261887110ea1c344398421095e2e7431f842f165a287c50e88650f4e300432d871d01fe15142a9887880bf006c24180508043014401082a3054a0ad400d805109062042010c05f0036045c028806907da0084054806100c502a600d804705e21bd4258834500ba036a035c01b022e071a02ec01b0c4a045c320804705e2132c342805d0b5a05e413c405f80be099400d86410c56300432a834500a2011c178838b071211f4236870d046e03fc5ce8051003611dc23e846d00d618fc1c583870aa60fac1ef84c3008e0e140548b41166628945a2844d089e02ac2788b3c815722b4434854b0a8a1da2054c051003611dc23e846d00d618fc1c583870aa60fac1ef84c30906011c1c280a90a8e150c2a48a13165e2cb40558869102e225418f80c31c2102ae0238385070e13c459540a987d60f7c261801b008e0e1445f88ad113217542578475167d01ae1c583870aa60fac1ef84c3008e0e1445388931142228c2578b2d0a8e2d02031c0c503e5017e028801b002a007c0c5401b80a2011c17886d107da0f7c1c283870166006c03580a900be1914055847f0b621c246c384670d720f5c60083b5009e11c43088243121a02bc031881b017e226a031c05f0c8a0f7c1f680b300d616c402382f100361c241c380511b0e1ae41da80ab08fe1b441c283d7009e119c0548c010c22090c486835500c618e43f2877d0af620c414e8126815f0144055846700be018c41c857b114902ae035801b008e1c44178405f80d6006c0588051008e0bc43688069070a0e1c45e88bf10f2184c15380ab115a0f5c31c804f00be1f8c40c871902fe198c06f882d0666228a055c0b1117a006c43c82a7008e0bc4368806b117e184c0288467114618e43ee8bb709c211c444c40a98166167c0238385087d01ae059804705e2167c1c2843f0c2a02a42ee806a803702cc02382f1070e006c14a80ab00c62ea40dd40ab80d202ac12784508157011c178801b07da1bdc1f285c90162230405986990e060e14055861513d2177c51340ab808e01a41f5838507ca191c5f5852f144206240be401b81660144034819500361e8c228401b81a20f7c1f680b3008e0bc42d880d7066e190c0ca838b002a006c00f83870aa61b3c35c8289180202ac0578069031a11ac1a6818e81a301440348385070e061405980d101af0abc1f683df0b6e0c1c24240d1890e014402382f108e21c1a060c6c10b9d02ce1c2838700a20f5c028806900c20e141bf81ba816302c41c2837f06f102c6028806906020c0c12587a2815f014400a801f017611e405940ab87da0f7c31786330b6102a602383ed070a0f946a98a2880d7011c1c28a1a80bb011c1788699070a283c508861480a302ac02e80af00a202ac02382f100d20fb41f58385002a006c00f83870c821934328848108d21be437f8c01149e12c4202866f00d6038406b81b904560ce439b405d87160e1c2bc85670afa22f45e1883e80a302c402382f1015202bc02e80510c9a300406086bd03821c32060c38b070e02c405480af008e0bc4028864d180203fc2a980ab01c20fb401083890182034406b40c1816202a4057804705e201443288387070a02ac5278069002a006c06080fb01ce01aa060c387070a02ac527801b03722e6a028c3df0156011c17880b107d602a4057805d198e15e40238385029e22bc0288b36815f02ac0238385070e28541e08a188153191c0bd405d8156017460082910c5a02ba02ec389008e0bc41c586890c2a02ac0348385002a006c1c385ff0cbe03040548651149e14d420284b100ba01ac07080d70372039e12281de81c3011c1c2838706a5035e17182dd10ad01761c38385149e01a402e80da81530f9405580b1008e01a41f68385091a02a40a788c501c2173c42a85c3167903062bc80aa8163011c17881150162193431988890ada2212058c115016211cc0cb40b181ce045406b8c01008e0e1444180b109be22440ba81931672134426a80c08327011c0cd82f082eb045407380d7180202c402382f10c2a220c0ba84f10326066e11b8463032f22242bd82468327011c1c285e5168502c608a888301ce035c6008175008e0e1407f8193016213c42ee8b448163039c08a80d71802064c1c281751106222c25988210162011c1788069167213d4586818d024a04bc437870d16ca0b545564193808e0bc411b86bb0f6105d6023838508822cdc023838501fe17745a0411583260e1c0238385022a2854073838b08e602bc31987cb02ea30020c9c387008e0e1408a8579142a039c595814f0c5230040ba85e51661053e20e88ae822b01a41c58385070e053c23d8a4f00ba045407f855312e904560738047070a053c1c38a4f01f2239423d81151801053e1c28387149e0f040a74175808e0bc41f683df07160e1434282c4829f) (ReplayFast.packedGroup 6 0x834149829598d62af2149c5dd049217c42f68171041a019c2cf84bd052602ba106c3c107f6324c3c083b317261c9c3c687a119da2dbc266841f065a152c282820d0f890a4e1d2816b049502be2f685f107820a345548029192602bc5c98aa281970fd42c6820301950926033859f097a0e94124808d14d217740b58a6e852337c4535424980ce167c25e83c1074a0a3c2f885ed154227ac5308aa9051a0fdc22a80290a5a2a8c6f88248851f177412ac5f1154d01de1fa87d080cf09542f28a471c1e0234536803b0bba2bac1e083fb074a17b45768067016236dc03b859b1b6a04e453f8d7f15c9019e2f68aed1c1e023453684bd0782387409c8ced0e521c9c3c1879d1926370c560806715c901b609c806c851329240468a6e818b1dfc062813908962f2467642559c0e17945238adf011a0a2453685dd19260954575424b95c2092c561428d954230dc54d4289948e30dc560416b87ee163410a8201192e36f469488f10c5a148c0d2816a850f0fec394878f0f3e2dfa13ac14917dd03c60488274807f03c4238803e850b145c5ac427b9a0638720b5c2150a4205ac5b442798d361fb20a9c08f02a509d610a8201185a148412b852306ba0dcc5c585cb082a19ac353426b9752174a113c09101f2310a0e6c6bb0d0a321a0a9c7ef17d2054c1138419029200640e64267882a375206fc7270f1a037c676408184020202131c11b02420dc451a4085811e2e5a040c08f184e147c109801904ae021404083671bc6052465441cb84020b440e540af8776343405e8429015e2a9a130c3bb17261744574425587762e4c2e88ae4849f1ac467e424b986e2922124c08b0161091e07f8abe848704e462842398b1a16ba0f9c1f3154508de2d487290e561e0c3c883930aba1332119c1a102f9035e06b82b2845f0b04290422b85821f32111c5e51651081e1eb88e683e702f455441ef8a1607a66a1816f1c3d077609d81d500ad061e1fc8186810f082404341d3894a379a0c4c0271be1016e20c8188808310f41f9804113c21654668805a83830fcc0e041c997e22a020e3c593040639420e1c58d1915070624c8188836b07ec33c812307b105ce07980a102562f7a08ccced16de04e410487df023101b608f8c3880c717ec3ce872716de1e3403681b50c7a0f0c1fd8d3b0f421c8c3cf87b50cda04fc0a0803b1b6a01c427f8383004a3544658806303a605cc24941bd843e02ca0ddc0111a01069e1dd8cdf00522f5202ac58d00aa29a40d38db50f3a2b7469b80bd0a062b8a02ace150a82015428184f915c637cc56e416b882a06140b54175805600f405080230346164c1018175025603c20d3c03b1b6a328c20a8adc81e3039414c80f11c59053e299814e82fb08940f640eb997e03aa0b5c4151aa62dec0bc407380e63422058c0b11515035e20a817c8163035c0d380b080bf0f5462d844507ba2f6c5c5851d02d6017c5cd41b9952e06de10088f0834f31ac2f28a92833708143468d28816302c451b4197882a0ba2065cc6d029d005600a80ca832b00540db40d3802a034a0c9c01516f1063e00a8c06831b0054667418b802a35d20c4c01517f1061e00a8cae830b0054330417f802a34920bec0150b3905ee00a84ea82f300541f84023802a008a0bac2c7044607ba0a7c015040619f42c6841901a608946d68c1b1b7a0b2c0d285230c1e174c2508046824f00542c6803d0832034c1128c2502222fb429185cc822f2c6458b4115844a35da086c5dd152903fe00a82e081af2a2407d80b1146e023452f83bb0bba322406b8a9481f717c454240af815e0e4205ec58d017903866318c388163179405840b38c8a390a058ca9301662a2c058802507f60f0c08689e714be01bc0ea8b710e3e1c8c02b8a950f1a1e842c68d3b1946105454884d31a6e2a242f680f7152d02c60588a8b13120382073ce150a46147a070ca9500de385438f85411c65035e2e88b93152102ce5498a8b01ce038401283c3151e297c03780d70bda370c38f8a9715221afc05940e181ce02c40708a8a81cf2a2c5b88a9481c30fec1e18e150a8201b43c887a1083e2a3c73084fd1be62a5a06fc4d31a75028e0518cd881b7279403740d78f3a1e843c6872316ea01b2068c5410d6217a2059c0350e4e1e346af8e1b00d901160b08044816302c405940c58932346a058c5f11516031405840c383ea030a062ca0d021a031458085ed019303dc55440c58d422c242f68aa911e203140fa852503aa181a062ca0d021a10d2061c8f1155102c605880b38be2179458340b195160f0c058858d016617c4037871f0e461e343d085ed00da370c5548541160a1afc0c340b38be22c0a058ca8b16e217c458440af86121e02010c01507ea31f4694821f0832385406986590cc22ea466c829305020a342538020815734446e140a98d0a323a035c5390a3d01a62c981f280c70984131871280c30b5c637405f837a2ea202ec6d10a3101461588cf8808f00546148d1d0d4d00860b48044803f010c20883d30761006e1e888da802b0054308804700d2007c2cf84cb00ba006c03584b1080a008445a80db0bce092c1cf4021803e149c00a401b802a1844028801b003e167c26584770041017600a861100a2006c00f859f0996011c17886fb0dea09ac010c015004222e430f889c8043005430d8619112d)) (q (ReplayFast.packedGroup 6 0x296c57f8b11004a0f140ee408787ea0e8c2c684151aa606a436180a280df0fd40c9858d0082039c52083c500de021c38f40e7951a290456a8025078a0ca206fcc6b01af008401d858d00822aec1de80d7151a324c3c08727194633b41f3841502722b546288c9514f1035e0208abb077a163406b87811925035e01d80cb80821c9c6518cb9082a2b52064c13b01c1019e01683f500cd00862cf80208047028401140218042035a036c52d03aa17f2034ccdb02f10086010804115ad008601083a501ce163420c8041074a27e454f89f503a2037c0648abb07ea326c0658a41074600d41e28be5004a149466d81a90e421d3403681ad16ca06841128068819301040e88ad3074a381429680c91c5e324c520800903421e04015803d00461ce40458e0d01422a3409c8e0281bf01040e8858d074a037c55d83f518d629041d18035078a2f9401285250e421d3411981ac81bf074470282331c5d036e0ea81d11499032e1fa83a50406049a036c3f513ea27e40a7402180da035c0fa8041074a00840468041074a293c55d80db148101b6020806d14ce01040658ad680db035c703858d00d903360eb88d480db07d402083a5153e2aec56981f7005238142968aad072603241128c1b0f0229046bb82c10e72022c7068a7900da2a32010c23515ae385406686450041035e0208a668197032c0208a9e819701041d2858d03ea27e44fa81f7155a05f400980ca81a3009c67883928193009c62c8c18818b144c13c40bd8a22035a053c44501e602da043c727194633b41f38242810705c46c083490272021c11d40638a1a3534244865102c1018622186c3098d01561fb81c280830f0402a85e516e2010405e806100c62bac5728adf018a0542031c061017a020c02a806f0e3e1c9c0208b6f04120fec1e0878d1ae215042f284bd074a018c2c685cd082a05ac56e406380aa2dc472f805500de1c843c18c7316e22b0c1fa80bd15ce0184570871f0e4e0104676813907820fec3c68d3b0896142434b8ba701a216da030c0bd01060154037871f0e4e01045b782090e421e0c63983c107f61e3469d844b1ae2150439187a10bca12f42f6841f09de018c2e582670c862b9455f8ae90b1a0fd435c85cd047e0f9c55880a718fa14c40308cd8814f01542f280bd07820104037871f0e461e841fd841f09de018c13380c915c9018e1e0805500de1c8c3d083fb083e13bc02083a500c602c42f680bd01061c7c3938ced02721c843c18c730f1a34ec22585e5097a2dc45758a0515862bbc57383f5039a2e9c11f8ab501a216d42988cd919de01862218427003a029c03040d180aa17945b88aeb0193080404140bd80aa01bc38f804107f60f0439187a101be107a041c083017a01042f285f103e62a92041c055009e07840ea83c1008201d404a806f0e461e8438f83fb1b8617b406f810e8083034402a806f0e421e0c63987230f42179425e83a5019203dc0aa8a6d15822b9404180b1008217ec56f415581ee0324068805500de0fec1e0871f0f1a35c42a08e150ab229aa07bc0c901a2015403787210f0631cc1e083fb0e3e1e346b885410e461e842f284bd1b8617b407b8a6d08322e2a07bce1514d2278c53180f714e103262f280c91c1d05462f68aec82332ba407f8ae2821f17c44748aa10a262aa2064c05500de1c843c18c730512043c2f284bd0be217b455089eb0191043e068805507820fec037871f0f1a34ec22587230f420e942fd85ed1b8617c40588aa9154629840aa8d0e81a301545b88a6f00aa2dc403787210f0631cc5618a050bca2bac25e80d10bda2b8407b8aee81a302f402a806f0e461e842f284bd16e20f041d285fb1b8602c40418ae6817b01545b8825480cf3634065812680ab019c1e0810f01a228cc2ee8a4900aa291405e819680ab019c087805501a228cc01d85dd149205442c6807107820fec1c183a5099e13c42488dc31b6a0a1c0d9879d016228f4393878d19460fd45b78c95099a0f9c1048a350a82172c08c86cb047e28ec13182010be90346087806701a229140a88c7b1492069e6f981978bda292a068c10f00aa019c1e08151015e163420c821f1c2a03442e74151841a043e125810f00aa019c1e083fb02a216340d381c50366107c0cb8abe838b019c124805507820e9427e84ff038a02c4649878104f60982124c06703e717b41e085f103e5071655f80bd1589069e02a810f02a200ec03383c1074a13c46da80b101e20a6a0a8c5dd074a2b0c649852d03660a3c3c081a70bda13bc39380b117722bba087c06718d6019c124858d00aa167c25e83a505260a540468a6314d614b40d98415034e17b427780b114e203e42d786bf18a6043c1b985c902a21c3c32881c4852b0a4c02a83a5052a02c427f829b83660a2214ac5f114c2329c551429380aa13c40d98a63011a0a262f88a9a849731ac0334249851e177414442378bba2b0a0e4ccd9073506ce0d98c9280ab019c02a8a430b3e12f41d281c902d60154106c5f11471072602a80af8bba292202ac2490076019c1e083a50bba17c410680b1015e2a845708055052902be1d2820d0162177412480670b3e12f41e080af049600a464982370f021c9c676813902d60722125c06704920e9410680b10bda17741258c3700760f0456280bd1b6a2afa106c5ed0be21774124806702e2) (q (ReplayFast.packedGroup 6 0x28e137812305ce060a041cabf0d7e17b4562407f80ce00f400080a3148a069c2d3403d80fe020c09481d5079a009420080331aa2006c2f881270e3e00f455140838002083403fc0a9010601fc056802504be037c53540ad8152020c03f80251bad01fe531807f157e00cc1e68b830bda1c7c5628727015a08e206fc5ed16fa29c2059c23f01570fd42c68d5317f608042908c9700d22d92054c001014629142f68b7d1495003e6b683cf001e05da051c001010605f451e408b8d22183c2a685cc8107317c033c02100ce000451f80f700422b240378acb1be603c2037c49109e20ff410f801b079a00c46e18be716c601bc3ce406780020084033407f8066006a033ca65159228fc01984011bea006c38f80f1159600f63938c5d0471006e6fa83cd0155000601e80df0002183400d808d083227d4731849b07a6079462680f3009a063c0ef82b11a9e12ec652403d80fe05c406f8001007a02340418ce300cd020e00d80df00fe022c5698001011a2a7c0e8803d0b1a008c0d080a31c5e020c1dc84f50ff2116456a40a383ea07dc08a8aac8107000401e801b01be01fc0458ad3004606840468a9f03a214b401489f50c1a2dcc3a887530e9e1d1c3c4875b072e10a40ba80831559022e06f801b02aa2aea03fc01b0002022c546401b8166338c00d80a300fd019e1e98c4d0ff201340ef845d04fe05a4706401b8166338c00080670166006c04685f10519006e2f884ad007a023420c858d15360fd468b8c9b0036108c25581850cd2049c4f68e2080ff0004046808b01f5019e00089ff00ce01fc051c0010052376c1d987a10be20f1c0468e0a80cf000404684190b1a019c051828880cf00842cf84bd00ce2ae203fc00100fe09d420c858d0162028c4ff8275029a2a2204bc41100ef06dc09040018002037c2088043015227d44fc819319c60f4c03b80968147010c1fa8bdd0146326a08ec7450e861cec3938d44818310040a184f909b1028e5f983d1075e336a000c0c10146037c0008411015206341e3852d00520a4452f40c18182028e00080ff01520004051811d078e00a429685f11be22a8c2f681b715d104762f88a850bda06e2051c00101fe037c000814f0146037c00080a90aaa025c0c940a3839e028c61b8a77023a2aaa051c1cf186e29dc55f8aab027613e43f087430452028c54d81b71589053e00080a9186e2a22000c0df19c602a4000814f03160584535419380862f120c5caf115e605f60148dd6829f0004060c17d14c501de3fc804d08ba01da000c0df19c6053c00080c102ff2b740b0c0290a5a0f1c6f840c18002388c0a74077842a04845fd82010d820972011c02b004500060a7859f097a037c000807719c62af402183d30ff2117402187f9089610441d7804d0802167c25e858d157e050c0df87c30bda1cbc2f88ac514a22a6c104820501820972000c0df19c6037c000816082fb037c02183d30ff2117420883af03ca167c25e80a907ea345c5f984430c6611946348d91012e09140e587d682c3317c55e4001829e13fc06f841100860f4c3fc844b18be2aac55f8123028633946c287430e961e743d980050002060c6dd8dbf05da0bac2be81aa829f037c671814e80ef037c054841107a60ebc02187f907ea345c03b8465012e31a20a7c0a9029e05360a68a8e82ab0f44662414f8152037c62f8a88829b00a46eb8a90821f389c6f840df8166008456340b38166008407b40b38b3e12f410a82010a4202cc2d58523034a2e2c2e584151bc6320433586cb0d2214ec06f8cd880ef0fd403b80df03363362078c5ed15a102a6078804307a61fe422b845d009a0794087814d029e02a454f85ef15b5053e13e81df1899053602183d30ff2115c22e841103ca338c11682c301520482099c2090455043e2cf84bd01e2010c08783d303ca1fe422e84570152049a094c5f114c102a620883af009a145c1b080a90321049e2f881b0821f03c4208858d1aa602442cf84bd0086043a090c2010a421b2c5fd410f988e0f4c0098c550ff2076c22e82190b5503c60108ac7004203c407bc5f11539039e1fe840115ed037e01683d508720e7206dc0f91a7d00fe097802b007d0326090878480ff0fdc24f80d2804301fc11682c3074a05ac01040a389f637fa04cc40700760322043c12114f101fe0108041153e01fc04383f7008216345338a41004a05fc56a83c51832100c38f878d1ae2150420c858d044a1732043c07f00820e94533841907ee16340938225040619f40e38dad0442062c135407f80822a7c1fb807f032632dc02080db03c201d41d28ad5148202540128087078a04a469e8a8c80ff0fdc2c6817f0082037c06d81e100ea01fc0b3809911be035c051407f80fe037e1fb858d02fe010456a80410b1a037c0fa81f71b322ab206fc3a5008200ec06f80d700ea059c0738075012e080c47040e7874a010401d80df01ae33b4394874d0e7630dc53c8abb12862a345b980091991037e61b807507ee145456a8a79157600a464a8e050a5a1ca43c18395085204cc0f740d782860532043ca4f040d01fe1d2851507ee1cf409880ef00fe11041328d4d07ae30fc1cc8c2080ff1454722873d01de110434b8de480df1e5c20c813900fe093c26e402181ae08d401083a501be01bc04384070082399c53c8a411b962b52051c4070082) (ReplayFast.packedGroup 6 0xa0c28b817d8ca236920bbc02707922bac1ff81771526374468941778082312c56641298bba001415f8a6e82230afc0024049989604446ef804881f70dcc0c84005800a03ec094817702f700042f280e682ef2e040bac0010bca2b7a024c4130092295428f8c770eae14e45e681688223104c52a8c27022205ea044c697011103ee07d823682db141c6b5416b8bba2b8207dc0fb008205862ee8ace81f7001407d8b810bae2b820abc5dd1cbd055664186c70d320c6a0a6c699190d03ee62f8b8115bd028e1f984490989001600280fb0146001454d41078002381a069c3f50b2232840e440a3800a028c00085e51549028e62f8222800b001406980a28157000405540d3829a001462f80ab8bca291a044c5931cb100162ee8004801f0fd4299800e810f06940f640698ca2078a007c58f00d100160a68005001e17940ac400f822a00160a680050bca003a030c419043e022400dc0191c8d003e10f8001001e006c54980611b662b92030c3cd09fe0ff46dd879d0f2e0f3c069401b8002039a007c08718960452002c14d00c200142f282c315d600cc1fa8041159e2814007801b15cd00160008033000a179400d8ae4800b000402080ab058617945668a01000901860a685e502a900161e7804d0822143c22c8107000a153407180611b7102ae04985e502aa055c0b080ab163505860008a9282af055c0208acf02b3317c5754157800213fc0198041159a0f3c1e68db511ee2b94286815082ab01040aa8157000229b20abcc5f15f9055657d800115f1054e1f483b0829f124438a414d8bba0532035c06b1c2d0536561812980021794560412784021f32090c331066a31fa08cc0010bba2a9a023c3e3008d045e35582cd0d4901661398058822b010456741099c0e0004147810881b704bc06d410980022a7c2ef8ad881cb04b407240398896007a01bc40b09ea12443e980370f66161438a4037828612443e981230f661ee439387970e2a1d2465c803700f613742c38183007234e4197823c81ff0f3c0978cd3005e03bc2228be107ba0e8424680171816079a07dc041153903de1e28d3a81cb2e3c66e80e502d903c61f08cdc81cf010456640df989a37345f140cd8be20332069c8db1c521fa2068c12f17c103362f38ad681871a240c84011803a0042059c36506b6019a058c5131ab902b61e788da8157317c05840a99bda1f5204dc5ed0135028e0208a3e813700042ed8ad8813305f45704097881a05143598d9500f902563068e368117047c04c401587920622008c0110029012e0258c74810f312c0a9408387ee1322007c00f081d01fe038830a80df0f2c3e0406d81ce2d2c2058af4802b109400a845e80430084036806f169e2c4203bc411008601541e9804d1b91019e208804d075e019a010c02116a62c4a037c4fb09e62c3a036c503163213dc58a4067997633ac14c4059888e02da02ac6471bf100f601e8aac808f0d0c19f85ce807b021c569402196ae045a002c1570d8a139a000c03d00422b1c01e800118be2aea000c03d000200142088059153e011c0fa81f7155a16346cc404794820f2c0364005805200f40008a4115a614b463981d507961e043c587390e4a00146a88a67009208945e58b631a5e026c09c81490bfa03446f78a7903ea000c1158108800b00f40008a4118e61e1c5c387810e721e243a983cb03aa14b45698029000a097c533400593f227d401484110092385410f8be916c6154467e8a8d02720d0c2fe80d103ea001400181af1ae609b453c815f02b22b5402a8aad06c604ac023405582460bbc6df403d8002008402a8a3f0002015410680670079016607f807680ab015401080f7010601561e6805507fa00f40e78025000201bc02c808b03c2025406688e7079e01fa045c055011600f203fca631c3229da02cc03d0c1a167c25e83f701a6127424d807f007a01bc2cf84bd00b20a22037c055004a00f4037808b0be2097c530408b899e025a037c03d0b3e12f40008059019a17b429685f10186181a02ac3cd007a0fdc2cf84bd00de022c61580ff093a126c4fe8aa3157e336402a85ef15d1022e208859f097a1554055824680df01bc01e841103aa14b42b5818d14d501be01e859f097a016407f806e810700f42cf84bd02d501fe66c821c80cf03fc04b4059882216346a983f70092385410f80d317ce15343f4849b031e1a2c34e81f90c4e16dc12685130e21011e693831c807b019c000803d1486011c534805915ba00cc200802513f610442cf84bd0b1a0f340ea8df500ae1c8438f81450f061c9c53d8c7300f217b455e820915c6326c1fa80691ab612a4253808a80b300cc4fd859f097a37d4390878318e6003c55e4047807a016403380470be22a82023c4cf009210442cf84bd0b1a087c5f487e919fa2a3c1a1817f157a0fd4059804680b300f456e800100ce169c56e8df30bda046201ec07f007a019c00083cd03aa01640f0808309e202a405183cf12de145c09340a980fe020c0128dd700ce00f402c8288810700f40338001010601fa051c09b079e239a041c0590b4e01be2f88aa280b307541e68025009210442c6821f1c2a2fa403787e90b9e150409c8c5f010631cc29685ed0f121e1c3c585fd01a21d4c38b87470e4a00140d7858100b20a7c30b82a10fba1d7c05484ff014502a654886bf152d)))) (q (q (ReplayFast.packedGroup 6 0xde01984ad0002002411a8021009e00b467184450142316c079817317b602e41f18bdf02da057c0b0816b015603a4136863500a200dc08d8679080e00ec0948117069602cc09c8141027e31fc16085b305e6243c4b6877505521c9c06e8079018e1cc201bc06d03a500ce0888021082a0704004402181ae00042de807502ae043c0af816102d604442058143092213d4029815102ce05fc01c8159012600cc6e0802101c21cb436887bf006e371a01cc1570222014c0bf8151009e13d42488143081600241c687e1023a303401c87b303061cec25b8dbf054a35cc30d8003017e3612029c00102be055c00480a101d605640198dc10e521cac3da87230fa605b40958bdf01aa075402940eb8002057c004817302da1f4c3da803881af002461b8159006630bc1dc8157021e3704735872a818701c42058d55007902ce0758cec80ef31240ac406f8166030a036c45b01ad019602881ba807f01d4203806c80130424004800102be007e5be8190801304240668001003e043c0af806502a200fc0b6807702b2044c08881fb00aa01bc3c080090e720322089c07503d101de0878151000200ac0488c471c0a03a40c6803b0e52325201fc06502a2043c00f803f02b20514000807711dd00fe1b380ab045a0b0c048803f033d0196055801f00ca039615f815880cb0494077809102ca019461a8dce80af0f1402b401f819a000400f40cb96fa1aaa00fc2bf003e032c0ac8ce31c0a03a40a881570b52063439440cb803e061c65b8158803f0afc00f40778e521e0c02acb8902bd00f61c08c4e803f000400f40218a320084471401f803e0564088815702be00f447581930052032a01ec10f02ae00e43da87d302da08d403a807702a2015401e40398286102c39487bd19da06fc01c80e880ef055c3da87d3022500f60748e0501c9007e03a8441007a059c03b815902ae0544703815f003e039407483d30a5a063a072c2f70b51007e11a80ab02be0ee407280e903ca007c22b845d009a06462f1812881cb0e94702403d807a056206bc6bf082a173c37e821906de194470940cb81d200ec702852907261e042cc80ca809b0134289836f1b1e064203bc0e501ad015600f84110086015472380af002601da0c7c37f12ad06365c2815e831714ac5c181b50e410626622816c8227044c0b64185827612dc66a820a82ff047c0a840e582760392089c1ff059216ec09583ef051607c400981ff014216ec52c82cd02560b241f784a70422044c6d581f1052e34120bdc7391b0603d20bbc0730e523452061ce41018503fe62f80fe82eb068c6564133894e35ba086c70f06821c4207ac7270e7201f4099810481af035c08640e5828603d201ec49f01c90016002803c82df00144a1416d800a2ab20b5c00513e5058e0028ad882c300144fb415f800a2b5a0acc0051481055e0028a8c82a3001453c4129800a2b6a08cc005145d04560028b2682230014569410f800a2b52086c005162103e60028b5081eb001457f40e9800a2b1a073c0051691036e0028b2281b3001451540cd800a2aea060c005153d02ae00289f8813300145334089858200561048126800b17c40028015011a17740558001154d00562ee8015015600045374041811a042200ac0ab0bba00040208ac301122b9c04c80ab0bba0004020808901362bbc5738ac3140a00542cf84bd086a14941e3810e8113001405585dd0002022205ecc13060a320200ac01501560004086401580ea02ac00080bd02ae0014084851706e639041428e1d015602442cf84bd0002080400a825b04ae05bc0ec821118620a646428241177611dc3b640bd815600042ee8a051cbe02ac0028109040202442cf84bd01d102ae2f880ab000a09a42f28a6d01820f1c2f280050182039c6718cfb15c902ae08480ab000a179454980910bda036c57640ab8bca042400280c104d201040278a9314da03e4200837f0a5a0f1c64487810f2e17742f68aeb15da0dcc28b8e1d015604e456f83f9017a2b942788491122626a426e832501b103062f28041158102ae0028091172d00fe0578e47034600fa044cce302290106020810880ef117403b4041800a08d40468041000200b404485e515be28045368071080202ac021841119c6007c1138ae50896117454984910182050c3e18d850e5e001c52885ed19e6082457685830b9e1b0403bc7d700ed02be0ff82c70a4102ae0bd8040811330dc0024041808231ac00240418082022408a4041811201042eb8acc811317942ee8158810b089c084406b887602d2031c6bf0b5e172c1f783ad18cd001603180cd000202bc2f8800480c700140558005015d012635f816c804f0b044c1401584020dcc28b8e4104ae083c10880e302fe31040ce4005802a001408c40159c0e00160318027000a0054020800102c100560008048800b0014013806300d602142f28ae50a5a0052042c5e5010a2a4a035c5e50bba2bac5be815080c704442f28a6d00021774537404587ee0222013c00500d60b0c0948001004e0f2402281750bca374c57240458082106410f8001004e0f2468381750bca28045668a9302c61fa470b84ff02be154453f8045092a047c3db842908b203d40318150825301ac00280010bca0afc536406b82521794002802702d605dc2ee806b1bae2b9a035c041159e104c035417f8502) (ReplayFast.packedGroup 6 0x7e002822d0586023c0a483730a2e085c720819d0046038a007c02f000a007c11682c30042009c00283f508260f3c056845708c2003c1cd4021800a007c1fa8025045a0b0c0148413079e02b43ac845d08ae034c00785b519360e6c05484a9088605742a7802080530014013c9930022001407c8c7b01cd00960028417094a36bc017401f800a007c63d81bd0231008e002808d04360d7c12c402182fa0a62009c7cf000900360028021095a00340094021800a00840b18e4900a500860008d071c0d0036027800c803f183406c40138026056200ec5990a7900660968150802b055c27a810e80270104002c0050131004604684ad02e2003600580cd02b2000462f800d0036000408a8b7101b5003600081d701d200940cc816280170424116821305860034055815f0002147c613820102c600640d181a518f603a466b800b002d00360ac8011001a1e1c5c4401182ae05fc091801e801b2e1c006838d0b3e0fe4016805b16fa123c0948c1f02ad00362cf802f021e36345c3821302ae1f4c006816d02720182006c599170e1d1c11682c309ea1f4c5b6818102da10a406a81ff174200440578175002635a417f80868017008401982d3088e01b2003c00702f10016028815f02120014088809b00130114094400784ee138c251866702f1001600680070212002c074803b004603f402f810f015608d403c8009095a03bc013811b000a0d9c102805902aa053409484f3012e082400a82cb0b5601b400e801300d5009e00680070212002c074803b00be043c011849100f2333408781450076009c3c981050582164c10081f11b6207ac00c8159010a0332013c40d0e5e1d0403e80890209003600580e900760e0c02f810f004601e44c7815e800f008c0ab8079001a033402b8006801b055c0118079001a001e003815e801b01e400580e900be043c01181450922055c08f84f5021208b401d838301fa103425680710b3e01942c98201006210a4215842d02f600ac07987b3097200341ed879b027a1a54397803f1ca5003603a80fd02ce043c0a2816b02c210342c585890eee1d543f8802705ae04dc05a809d00520032013c1fd0cf601744a9400b80f2009c0af809f00f2009c0af858500be043c0118145081a01c4003815700721ca4396872f0e7601cc3df803d001600dc06680c9025205b428b80fe807303b403b402798be0334013803182b2017c087802301da339c39440278046017c08780790326313401887290e7604240118091048a049c0138156806303cc1e98c5f028a0024655820b041203042d582010179008e018815f0046056402b82bf0199008e02f810f0096055c0a1815100f2103403d872d0f7e06fc225803900860f4c1188022807301e402f810f0922103401c807100f61ca43b5804b02ae13d40a1872d0f7e13742e2872b0f2200c40af8151015608d4004807501d2106c01d83ab02963814066407b8062057c04a805f021e012c0ab814302a202ac11a8079081a2fd4060807b19da082407483d30b2608040ba81270b560b3c12e845d046100c601880790b0a017c087804b02ae050c0a88491081a01c403a815901263704061808b01421ca4066816d026a1dac09580e910022f7c66980f11bc100c603c858500be043c025815702860544248840d00e200e403f840919e61cbc3d9844b17ea1f4c060816d197201ec6768031041203a41e98153068d00e61c080cd00120e0c01c80e88097012c0a84069813604a2025c05f00f20254053804b00a7177c060404b8b26145c0558235001208041b9817500d2084408680e30ca20a640a380a51c3a012c02940698b2608040ba83730a2e049c12b8253059e02440348c84814f182403c409f8bb2030204ac1290bb601e2043c0b5016e027c1384007812a001c2068087012b12542c2840d02ee01fc00187411ca5022e3e9814f0f65021e0058cc280f300240b1406d9822021c3074065807610340a8817f092a04ec0c284b701821ecc10080f480bf01440af8057019a017c0748ce301c9017e028815f00ae03340048e5b02c5015e004816318be31ac029c0e916e20562028c00900590036006810304122daa01fc2c10202338201ccc5b07ba111406f8bda804310ec010403789223762019c0a104260804613851f14aa088404a810b002633da017c15f005b17540b1401f8d5205b200dc16318f603a200bc60d0826309c28f8a55067605a414180cf0a720eda004c0010012057a008c1ff0a410026083801f001200b41e78011046a000400d802f088a0e8400b8b950bc604a428b80fa802f11141e7802f074203bc6698411025e034402c80171af236a2016c009007e00b40a8810f01d2051402f8159004a075402b4011801200b400d807507e6145421e802f0e7a334c07781311c4a07a4062801119d100b600d87e70011008622b8132803700047038157006e00cc2568001004201d40af817f003605b409b8679005a024c06588dc805b002401683d5088a03cc0538bdb00ca02d200dc03700660024010803901d2006c6b6403982a2022c0ff822e806f00dc01980010012008403a80ab012600bc222803916fa057c0b686790246028425681290d5614041a5890711ba23d409082b912bd00e60508445005e129411a82ab0256393c19d8cf717be02ec0ad821919820bd417e819504a1)) (q (ReplayFast.packedGroup 4 0x125460f81290a1a018a004c007005e000c0af80490321000e00280070026023c017821f0fd204e40078151015608b4161808d02b2043c0048497001a004400a83b9079e033402a87810f161ce4392800b016205bc081800317050056002821f002a1fa446d8d7b00ce033c22b835f068601bc0268aae80230014006800f0026023c003802f043e1fa40048413045a0b0c289800b079e334c0238066801b001c00d40098506332a003c005010200140ab800700220442003c009000a00041168019001e0b0c00b80050da2000400c841308b2003408883f70932141c003400f803e003c034401f801e006e09485e302bd006600d8004802b001420c86b90b2e173a007c00f0a26005405180cc802b001400780190d261a1c00a822d058602340ac80ab005e2fdc08780550f021e3400f80e91a82183c607854d1879007e002822d058602340ac840301ee0cac2258541086e178200cc00f0a26110471e4015801e127c07e80190105003e007801f0017001404680cd00160442007c005003e003c5fb8023002a0084002808d02b20f140744015800a008c00f800f17ee087c05687e9089604e40888157002a043c2958005092210646228bfb02da1ac40da87bd09b5008e00f800f0002057a010c005011a0564088815701d2005401a818b0311) (q (ReplayFast.packedGroup 1 0x6420c8005043e003c5c58bfb0a460072001c005000e057c0078151011a0564009808f02ae00bc10f80031b66351c06680550f0e2e1c0048111023e) (ReplayFast.packedGroup 0 0x281630002000a002c5df0009000e0018e06800b0304001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19031 : (runProg 6 (evenMask 217) (s19031,get4 s19031 0) p19031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h56 h70 h74 h82 h85 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3983 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1125 85),(R (R Z6092 u6 6) u70 70),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u37 Z1962 37),(R u121 Z2932 121)⟩,⟨⟨(R Z347 u69 69),Z4560,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6930 u6 6) u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2268 108),Z3183⟩,⟨⟨Z630,(R Z4869 u8 8),Z630,Z630⟩,⟨Z1533,Z7424,Z1533,Z1533⟩,Z2451,Z3303⟩,⟨⟨(R Z799 u8 8),Z5405,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2671 52),Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1186 85),Z6552,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u57 Z2067 57),(R u57 Z2955 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4624,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1398 27),(R (R Z6976 u6 6) u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2313 101),Z3203⟩,⟨⟨Z681,Z5086,Z681,Z681⟩,⟨(R u27 Z1558 27),Z7650,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2525 121),Z3352⟩,⟨⟨Z830,Z5677,Z830,Z830⟩,Z1762,(R u56 Z2764 56),Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4308,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1230,(R (R (R Z6723 u6 6) u70 70) u104 104),Z1230,Z1230⟩,(R u108 (R u74 Z2156 74) 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z6998 u6 6) u70 70),Z1447,Z1447⟩,Z2374,Z3246⟩,⟨⟨Z732,Z5175,Z732,Z732⟩,⟨(R u91 Z1597 91),Z7757,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2594,Z3449⟩,⟨⟨(R u91 Z977 91),Z5788,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u52 Z1824 52),(R u56 Z2813 56),Z3756⟩⟩,⟨⟨⟨Z186,Z4464,Z186,Z186⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6889 u6 6) u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2250 108),(R u121 Z3136 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4769 u8 8),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1506,(R (R Z7025 u6 6) u70 70),Z1506,Z1506⟩,Z2427,(R u56 Z3273 56)⟩,⟨⟨Z768,Z5318,Z768,Z768⟩,Z1642,(R u52 Z2650 52),Z3566⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z6030 u6 6) u70 70),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u101 Z1891 101),(R u56 Z2869 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,(R (R Z6100 u6 6) u70 70),Z1148,Z1148⟩,(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4580,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z6936 u6 6) u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2272 108),Z3188⟩,⟨⟨Z644,(R Z4892 u8 8),Z644,Z644⟩,⟨Z1538,Z7432,Z1538,Z1538⟩,Z2464,(R Z3312 u120 120)⟩,⟨⟨Z811,Z5470,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2712 37),Z3639⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4224,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1194,Z6564,Z1194,Z1194⟩,Z2117,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z488 74),Z4648,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1402 27),(R (R Z6981 u6 6) u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2322 101),Z3207⟩,⟨⟨Z701,Z5113,Z701,Z701⟩,⟨(R u27 Z1565 27),Z7685,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2553 52),Z3384⟩,⟨⟨(R u18 Z898 18),Z5732,(R u18 Z898 18),(R u18 Z898 18)⟩,Z1787,(R Z2778 u38 38),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,(R (R Z6729 u6 6) u70 70),Z1238,Z1238⟩,(R u74 Z2161 74),Z3052⟩,⟨⟨(R u91 Z550 91),(R Z4752 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1481 85),(R (R Z7003 u6 6) u70 70),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2379,Z3259⟩,⟨⟨Z752,Z5184,Z752,Z752⟩,⟨Z1620,(R Z7770 u104 104),Z1620,Z1620⟩,(R u52 Z2601 52),Z3475⟩,⟨⟨Z985,Z5808,Z985,Z985⟩,Z1831,(R Z2853 u120 120),Z3763⟩⟩,⟨⟨⟨Z190,Z4488,Z190,Z190⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6895 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2255 108),(R u121 Z3143 121)⟩,⟨⟨Z596,(R Z4792 u8 8),Z596,Z596⟩,⟨Z1512,(R (R Z7030 u6 6) u70 70),Z1512,Z1512⟩,Z2432,(R u56 Z3279 56)⟩,⟨⟨Z773,Z5354,Z773,Z773⟩,Z1647,(R u56 (R u52 Z2654 52) 56),Z3574⟩,⟨⟨(R u85 Z1070 85),(R (R Z6054 u6 6) u70 70),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1896 101),(R u56 Z2873 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1176 85),Z6496,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z1996 101),Z2946⟩,⟨⟨Z396,Z4588,Z396,Z396⟩,⟨(R u91 Z1389 91),(R (R Z6941 u6 6) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2278 37),Z3195⟩,⟨⟨Z660,Z5020,Z660,Z660⟩,⟨Z1542,(R Z7463 u104 104),Z1542,Z1542⟩,Z2471,(R Z3316 u120 120)⟩,⟨⟨Z819,Z5496,Z819,Z819⟩,(R Z1734 u38 38),(R u101 Z2734 101),Z3645⟩⟩,⟨⟨⟨Z88,Z4260,Z88,Z88⟩,⟨(R u56 Z1208 56),Z6684,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R (R Z2140 u10 10) u44 44),(R u121 Z2979 121)⟩,⟨⟨(R u74 Z504 74),Z4668,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),(R (R Z6987 u6 6) u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2342,Z3211⟩,⟨⟨(R u74 Z710 74),Z5151,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1580 91),Z7738,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2573,Z3432⟩,⟨⟨Z936,Z5767,Z936,Z936⟩,Z1813,(R Z2800 u120 120),Z3724⟩⟩,⟨⟨⟨Z161,Z4384,Z161,Z161⟩,⟨Z1248,(R Z6840 u104 104),Z1248,Z1248⟩,(R Z2193 u44 44),(R u108 Z3097 108)⟩,⟨⟨(R u91 Z558 91),(R Z4757 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1488 85),(R (R Z7008 u6 6) u70 70),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2388,Z3264⟩,⟨⟨Z757,Z5192,Z757,Z757⟩,⟨Z1630,(R Z7806 u104 104),Z1630,Z1630⟩,Z2639,Z3493⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z5816,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,Z1848,(R Z2857 u120 120),Z3833⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4520,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z1345 74),(R (R Z6900 u6 6) u70 70),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u108 Z2260 108),Z3158⟩,⟨⟨(R u74 Z605 74),(R Z4838 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1519,Z7076,Z1519,Z1519⟩,Z2437,Z3283⟩,⟨⟨Z777,Z5376,Z777,Z777⟩,Z1651,(R u56 (R u52 Z2660 52) 56),Z3591⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6066 u6 6) u70 70),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u56 (R u52 Z2878 52) 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R Z6538 u104 104),Z1181,Z1181⟩,(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨(R Z404 u104 104),Z4604,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1393 91),(R (R Z6971 u6 6) u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u101 Z2304 101),Z3199⟩,⟨⟨(R Z670 u69 69),Z5078,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1546,Z7482,Z1546,Z1546⟩,(R Z2485 u104 104),Z3337⟩,⟨⟨Z824,Z5579,Z824,Z824⟩,Z1752,(R u101 (R u85 Z2742 85) 101),Z3666⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4284,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1219 56),(R (R Z6719 u6 6) u70 70),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2145 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z509 74),Z4688,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1426 91),(R (R Z6992 u6 6) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2353 u38 38),Z3239⟩,⟨⟨Z724,Z5159,Z724,Z724⟩,⟨(R u91 Z1590 91),(R Z7743 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2590 u82 82) u116 116),Z3441⟩,⟨⟨(R u91 Z967 91),Z5777,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1818,Z2804,Z3749⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4424,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1252 u120 120),Z6855,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2201 108),(R u57 Z3110 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4762 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1501,(R (R (R Z7014 u6 6) u70 70) u104 104),Z1501,Z1501⟩,Z2404,(R u56 Z3269 56)⟩,⟨⟨Z761,Z5276,Z761,Z761⟩,Z1635,(R Z2645 u116 116),Z3545⟩,⟨⟨Z1021,Z5854,Z1021,Z1021⟩,(R u37 Z1885 37),(R u56 Z2863 56),Z3854⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4536,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1365 27),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2264 108),Z3178⟩,⟨⟨(R u108 Z609 108),(R Z4862 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1529,Z7142,Z1529,Z1529⟩,Z2444,Z3296⟩,⟨⟨Z787,Z5385,Z787,Z787⟩,Z1655,(R u56 (R u52 Z2664 52) 56),Z3614⟩,⟨⟨(R u18 Z1108 18),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R (R Z1957 u70 70) u104 104),(R u57 Z2924 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3988 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1130 85),(R (R Z6094 u6 6) u70 70),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨(R Z348 u69 69),Z4564,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1381 91),(R (R Z6931 u6 6) u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2269 108),Z3184⟩,⟨⟨Z640,(R Z4870 u8 8),Z640,Z640⟩,⟨Z1535,Z7428,Z1535,Z1535⟩,Z2455,Z3306⟩,⟨⟨(R Z801 u8 8),Z5409,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 (R u1 Z1672 1) 37),Z2700,Z3633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4172,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1188 85),Z6558,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u121 Z2096 121),(R u57 Z2956 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4632,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1399 27),(R (R Z6977 u6 6) u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2316 101),Z3204⟩,⟨⟨Z687,Z5087,Z687,Z687⟩,⟨(R u27 Z1559 27),(R Z7652 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2529 121),Z3353⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5678,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1763,(R u56 Z2766 56),Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4312,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1232,(R (R Z6725 u6 6) u70 70),Z1232,Z1232⟩,(R u108 Z2157 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z522 27),Z4724,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1469 u21 21),(R (R Z6999 u6 6) u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2376,Z3251⟩,⟨⟨Z733,Z5176,Z733,Z733⟩,⟨(R u91 Z1598 91),Z7760,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2595 52),Z3469⟩,⟨⟨(R u91 Z979 91),Z5796,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1825,(R u56 Z2815 56),Z3757⟩⟩,⟨⟨⟨Z187,Z4468,Z187,Z187⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6891 u6 6) u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2252 108),(R u121 Z3137 121)⟩,⟨⟨(R u74 Z592 74),(R Z4777 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1507,(R (R Z7026 u6 6) u70 70),Z1507,Z1507⟩,Z2429,Z3274⟩,⟨⟨Z770,Z5321,Z770,Z770⟩,Z1643,(R u52 Z2651 52),Z3569⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z6032 u6 6) u70 70),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u101 Z1892 101),(R u56 (R u52 Z2870 52) 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4028 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,(R Z6262 u104 104),Z1158,Z1158⟩,(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨⟨Z384,Z4584,Z384,Z384⟩,⟨(R u91 Z1385 91),(R (R Z6937 u6 6) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2274 108),Z3192⟩,⟨⟨Z647,(R Z4896 u8 8),Z647,Z647⟩,⟨Z1539,Z7442,Z1539,Z1539⟩,Z2465,Z3313⟩,⟨⟨Z815,Z5472,Z815,Z815⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2714 37),Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4228,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1199,(R Z6572 u104 104),Z1199,Z1199⟩,Z2122,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z497 74),Z4652,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1403 27),(R (R Z6982 u6 6) u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2325,Z3208⟩,⟨⟨(R u74 Z703 74),Z5128,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1566 27),(R Z7733 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 (R u18 Z2554 18) 52),Z3385⟩,⟨⟨(R u18 Z904 18),Z5755,(R u18 Z904 18),(R u18 Z904 18)⟩,Z1788,Z2784,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1239,(R (R Z6730 u6 6) u70 70),Z1239,Z1239⟩,Z2170,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z554 91),(R Z4753 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1482 85),(R (R Z7004 u6 6) u70 70),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2380,Z3260⟩,⟨⟨Z753,Z5185,Z753,Z753⟩,⟨Z1622,(R Z7771 u104 104),Z1622,Z1622⟩,(R u52 Z2604 52),Z3488⟩,⟨⟨Z989,Z5809,Z989,Z989⟩,(R u52 Z1834 52),(R Z2854 u120 120),Z3799⟩⟩,⟨⟨⟨Z191,Z4508,Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6896 u6 6) u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2256 108),(R u121 Z3144 121)⟩,⟨⟨(R u74 Z602 74),(R Z4804 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1513,(R (R Z7034 u6 6) u70 70),Z1513,Z1513⟩,Z2433,Z3280⟩,⟨⟨Z774,Z5361,Z774,Z774⟩,Z1648,(R u52 Z2655 52),Z3575⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6056 u6 6) u70 70),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1898 101),(R u56 Z2875 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1177 85),Z6533,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z1997 101),(R u57 Z2947 57)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4592,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u91 Z1390 91),(R (R Z6943 u6 6) u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2281 37),Z3196⟩,⟨⟨(R Z665 u69 69),Z5036,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1543,(R Z7467 u104 104),Z1543,Z1543⟩,(R u108 Z2473 108),Z3317⟩,⟨⟨Z820,Z5500,Z820,Z820⟩,(R Z1735 u38 38),(R u101 (R u85 Z2736 85) 101),Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4264,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1210 56),(R (R Z6713 u6 6) u70 70),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R (R Z2141 u10 10) u44 44),(R u121 Z2980 121)⟩,⟨⟨(R u74 Z506 74),Z4672,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1423 91),(R (R Z6989 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2345,Z3219⟩,⟨⟨Z713,Z5152,Z713,Z713⟩,⟨(R u91 Z1584 91),Z7739,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2584,Z3433⟩,⟨⟨(R u27 Z941 27),Z5773,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1814,(R Z2801 u120 120),Z3742⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4404,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1249 u120 120),Z6847,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R Z2194 u44 44),(R Z3100 u116 116)⟩,⟨⟨Z560,(R Z4758 u8 8),Z560,Z560⟩,⟨(R u85 Z1493 85),(R (R (R Z7010 u6 6) u70 70) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2389,(R u56 Z3266 56)⟩,⟨⟨Z758,Z5215,Z758,Z758⟩,⟨Z1631,(R Z7807 u104 104),Z1631,Z1631⟩,(R Z2641 u116 116),Z3495⟩,⟨⟨(R u18 Z1003 18),Z5841,(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u108 Z1853 108),Z2858,Z3835⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4524,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u74 Z1352 74),(R (R Z6917 u6 6) u70 70),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u108 Z2261 108),Z3172⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4853 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1523,Z7077,Z1523,Z1523⟩,Z2438,(R u56 Z3284 56)⟩,⟨⟨Z778,Z5377,Z778,Z778⟩,Z1652,(R u52 Z2661 52),Z3596⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z1936 101),(R u56 Z2879 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R Z6540 u104 104),Z1182,Z1182⟩,(R Z2009 u104 104),(R u57 Z2952 57)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4612,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z6972 u6 6) u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2307 101),Z3200⟩,⟨⟨Z671,Z5082,Z671,Z671⟩,⟨Z1550,Z7486,Z1550,Z1550⟩,(R u57 Z2493 57),Z3339⟩,⟨⟨Z826,Z5584,Z826,Z826⟩,Z1759,(R u101 (R u85 Z2745 85) 101),Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4292,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1222 u8 8),(R (R Z6720 u6 6) u70 70),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 (R u74 Z2147 74) 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z510 74),Z4692,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1427 91),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2359,Z3240⟩,⟨⟨Z726,Z5162,Z726,Z726⟩,⟨(R u91 Z1591 91),(R Z7745 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2591 u82 82) u116 116),Z3443⟩,⟨⟨(R u91 Z970 91),Z5778,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1819,(R Z2805 u120 120),Z3750⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4428,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1253 u120 120),(R Z6858 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u108 Z2203 108),(R u57 Z3112 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4765 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1502,(R (R (R Z7015 u6 6) u70 70) u104 104),Z1502,Z1502⟩,Z2405,Z3270⟩,⟨⟨Z763,Z5283,Z763,Z763⟩,Z1636,Z2646,Z3547⟩,⟨⟨Z1032,Z5866,Z1032,Z1032⟩,(R (R u37 Z1888 37) u38 38),(R u56 (R u52 Z2864 52) 56),Z3858⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4544,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z6926 u6 6) u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2265 108),Z3180⟩,⟨⟨(R u108 Z611 108),(R Z4863 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1530,Z7143,Z1530,Z1530⟩,Z2445,Z3297⟩,⟨⟨Z790,Z5388,Z790,Z790⟩,Z1656,(R u56 (R u52 Z2665 52) 56),Z3616⟩,⟨⟨(R u18 Z1113 18),(R (R Z6080 u6 6) u70 70),(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u37 Z1959 37),(R u57 Z2929 57),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4008 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1136,(R (R Z6096 u6 6) u70 70),Z1136,Z1136⟩,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),Z4568,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1382 91),(R (R Z6934 u6 6) u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2270 108),Z3186⟩,⟨⟨Z642,(R Z4874 u8 8),Z642,Z642⟩,⟨Z1536,Z7429,Z1536,Z1536⟩,(R Z2458 u44 44),Z3309⟩,⟨⟨Z806,Z5410,Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3635⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4188,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1190 85),Z6561,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u121 Z2106 121),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z443 65),Z4640,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),(R (R Z6979 u6 6) u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2317 101),Z3205⟩,⟨⟨(R u74 Z698 74),Z5099,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1560 27),(R Z7664 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2541,Z3359⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5705,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1765,(R u56 Z2768 56),Z3696⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4320,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1233,(R (R Z6726 u6 6) u70 70),Z1233,Z1233⟩,(R u108 (R u74 Z2158 74) 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z531 27),Z4728,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R (R Z7000 u6 6) u70 70),Z1470,Z1470⟩,Z2377,Z3257⟩,⟨⟨Z739,Z5180,Z739,Z739⟩,⟨Z1606,Z7761,Z1606,Z1606⟩,(R u52 Z2597 52),Z3470⟩,⟨⟨(R u91 Z980 91),Z5799,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u52 Z1828 52),Z2817,Z3758⟩⟩,⟨⟨⟨Z188,Z4472,Z188,Z188⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6892 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2253 108),(R u121 Z3138 121)⟩,⟨⟨(R u74 Z593 74),(R Z4788 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1510,(R (R Z7028 u6 6) u70 70),Z1510,Z1510⟩,Z2430,(R u56 Z3275 56)⟩,⟨⟨Z771,Z5331,Z771,Z771⟩,Z1645,(R u56 (R u52 Z2652 52) 56),Z3570⟩,⟨⟨(R Z1040 u116 116),(R (R Z6042 u6 6) u70 70),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z1894 101),(R u56 (R u52 Z2871 52) 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u21 21),Z6304,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨⟨Z385,Z4585,Z385,Z385⟩,⟨(R u91 Z1387 91),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2275 108),Z3193⟩,⟨⟨Z648,Z4988,Z648,Z648⟩,⟨Z1540,(R Z7445 u104 104),Z1540,Z1540⟩,(R u108 Z2467 108),(R Z3314 u120 120)⟩,⟨⟨Z817,Z5478,Z817,Z817⟩,Z1712,(R u101 Z2729 101),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R Z6618 u104 104),Z1201,Z1201⟩,Z2134,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z499 74),Z4656,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1404 27),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2329,Z3209⟩,⟨⟨(R u74 Z704 74),Z5133,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1570 27),Z7735,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 (R u18 Z2557 18) 52),Z3386⟩,⟨⟨(R u18 Z906 18),Z5759,(R u18 Z906 18),(R u18 Z906 18)⟩,Z1799,Z2797,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,(R Z6821 u104 104),Z1241,Z1241⟩,Z2181,(R u108 Z3090 108)⟩,⟨⟨(R u91 Z555 91),(R Z4755 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,(R (R Z7006 u6 6) u70 70),Z1483,Z1483⟩,Z2381,Z3262⟩,⟨⟨Z754,Z5190,Z754,Z754⟩,⟨Z1628,Z7784,Z1628,Z1628⟩,Z2632,Z3489⟩,⟨⟨(R u52 Z999 52),Z5814,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u52 Z1837 52),(R Z2855 u120 120),Z3811⟩⟩,⟨⟨⟨Z192,Z4512,Z192,Z192⟩,⟨Z1307,(R (R Z6898 u6 6) u70 70),Z1307,Z1307⟩,(R u108 Z2257 108),(R u121 Z3150 121)⟩,⟨⟨(R u74 Z603 74),(R Z4811 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1515,(R (R Z7035 u6 6) u70 70),Z1515,Z1515⟩,Z2434,(R u56 Z3281 56)⟩,⟨⟨Z775,Z5371,Z775,Z775⟩,Z1649,(R u56 (R u52 Z2658 52) 56),Z3579⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6058 u6 6) u70 70),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z1899 101),(R u56 (R u52 Z2876 52) 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1178 85),Z6534,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z1998 101),(R u57 Z2949 57)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4596,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u91 Z1391 91),(R (R Z6944 u6 6) u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2285 37),Z3197⟩,⟨⟨(R Z666 u69 69),Z5073,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1544,Z7474,Z1544,Z1544⟩,(R u108 Z2474 108),Z3321⟩,⟨⟨Z822,Z5550,Z822,Z822⟩,Z1736,(R u101 Z2738 101),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4272,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1214 56),(R (R Z6715 u6 6) u70 70),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R (R Z2143 u10 10) u44 44),(R u121 Z2981 121)⟩,⟨⟨(R u74 Z507 74),Z4676,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1424 91),(R (R Z6990 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2348,Z3233⟩,⟨⟨(R u74 Z716 74),Z5154,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1585 91),Z7740,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2588 u116 116),Z3434⟩,⟨⟨(R u27 Z954 27),Z5774,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1815,(R Z2802 u120 120),Z3743⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4412,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1250 u120 120),(R Z6848 u104 104),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2197 108),Z3105⟩,⟨⟨Z565,(R Z4759 u8 8),Z565,Z565⟩,⟨Z1496,(R (R (R Z7011 u6 6) u70 70) u104 104),Z1496,Z1496⟩,Z2392,Z3267⟩,⟨⟨Z759,Z5233,Z759,Z759⟩,⟨Z1632,(R Z7811 u104 104),Z1632,Z1632⟩,(R Z2642 u116 116),Z3530⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z5850,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,(R u108 Z1859 108),(R u56 (R u52 Z2860 52) 56),Z3837⟩⟩,⟨⟨⟨Z300,Z4528,Z300,Z300⟩,⟨(R Z1355 u82 82),(R (R Z6921 u6 6) u70 70),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u108 Z2262 108),Z3173⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4857 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1527,(R Z7137 u104 104),Z1527,Z1527⟩,Z2439,Z3291⟩,⟨⟨Z783,Z5379,Z783,Z783⟩,Z1653,(R u52 Z2662 52),Z3598⟩,⟨⟨Z1095,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1095,Z1095⟩,(R u101 Z1937 101),(R u57 Z2915 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z6545,Z1183,Z1183⟩,(R u56 Z2028 56),(R u57 Z2953 57)⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨(R u27 Z1396 27),(R (R Z6973 u6 6) u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u101 Z2310 101),Z3201⟩,⟨⟨Z674,Z5083,Z674,Z674⟩,⟨Z1552,Z7643,Z1552,Z1552⟩,(R u121 Z2516 121),Z3341⟩,⟨⟨Z828,Z5616,Z828,Z828⟩,Z1760,(R u101 (R u85 Z2746 85) 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1228,(R (R Z6721 u6 6) u70 70),Z1228,Z1228⟩,(R u108 Z2154 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z511 74),Z4700,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1429 91),(R (R Z6995 u6 6) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2365,Z3241⟩,⟨⟨Z728,Z5163,Z728,Z728⟩,⟨(R u91 Z1592 91),(R Z7746 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2592 u82 82),Z3445⟩,⟨⟨(R u91 Z971 91),Z5780,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u52 Z1821 52),Z2806,Z3752⟩⟩,⟨⟨⟨Z184,Z4432,Z184,Z184⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6871,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2205 108),(R u57 Z3118 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4766 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1504,(R (R Z7022 u6 6) u70 70),Z1504,Z1504⟩,Z2406,Z3271⟩,⟨⟨Z764,Z5305,Z764,Z764⟩,Z1640,(R u56 (R u52 Z2648 52) 56),Z3563⟩,⟨⟨(R Z1036 u82 82),Z5868,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1889 101),(R u56 (R u52 Z2865 52) 56),Z3859⟩⟩,⟨⟨⟨Z326,Z4548,Z326,Z326⟩,⟨(R u91 Z1378 91),(R (R Z6927 u6 6) u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2266 108),Z3181⟩,⟨⟨Z618,(R Z4866 u8 8),Z618,Z618⟩,⟨Z1531,Z7170,Z1531,Z1531⟩,Z2449,Z3300⟩,⟨⟨Z793,Z5389,Z793,Z793⟩,Z1657,(R u56 (R u52 Z2666 52) 56),Z3619⟩,⟨⟨(R (R Z1119 u6 6) u21 21),(R (R Z6084 u6 6) u70 70),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,(R u37 Z1960 37),(R u121 Z2930 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4012 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z6098 u6 6) u70 70),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨(R Z350 u69 69),Z4572,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z6935 u6 6) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2271 108),Z3187⟩,⟨⟨Z643,(R Z4887 u8 8),Z643,Z643⟩,⟨Z1537,Z7431,Z1537,Z1537⟩,(R u108 Z2462 108),(R Z3311 u120 120)⟩,⟨⟨Z809,Z5467,Z809,Z809⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2708 37),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6562,Z1193,Z1193⟩,Z2112,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z450 65),Z4644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R Z6980 u6 6) u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2320 101),Z3206⟩,⟨⟨Z700,Z5112,Z700,Z700⟩,⟨(R u27 Z1564 27),(R Z7665 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2552 52),Z3382⟩,⟨⟨(R u18 Z894 18),Z5716,(R u18 Z894 18),(R u18 Z894 18)⟩,Z1773,Z2771,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4324,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R Z6728 u6 6) u70 70),Z1235,Z1235⟩,(R u108 (R u74 Z2159 74) 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z544 91),Z4732,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1475 85),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2378,Z3258⟩,⟨⟨Z751,Z5181,Z751,Z751⟩,⟨Z1618,Z7766,Z1618,Z1618⟩,(R u52 Z2600 52),Z3472⟩,⟨⟨(R u91 Z982 91),Z5805,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u52 Z1830 52),Z2850,Z3762⟩⟩,⟨⟨⟨Z189,Z4476,Z189,Z189⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2254 108),(R u121 Z3142 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4789 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1511,(R (R Z7029 u6 6) u70 70),Z1511,Z1511⟩,Z2431,(R u56 Z3278 56)⟩,⟨⟨Z772,Z5338,Z772,Z772⟩,Z1646,(R u56 (R u52 Z2653 52) 56),Z3572⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z6044 u6 6) u70 70),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u101 Z1895 101),(R u56 (R u52 Z2872 52) 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1175 85),Z6494,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨⟨Z387,Z4587,Z387,Z387⟩,⟨(R u91 Z1388 91),(R (R Z6940 u6 6) u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2276,Z3194⟩,⟨⟨Z656,Z5010,Z656,Z656⟩,⟨Z1541,(R Z7462 u104 104),Z1541,Z1541⟩,(R u108 Z2468 108),(R Z3315 u120 120)⟩,⟨⟨Z818,Z5494,Z818,Z818⟩,Z1726,(R u101 Z2732 101),Z3644⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4252,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u56 Z1205 56),(R Z6624 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R Z2138 u44 44),(R u121 Z2978 121)⟩,⟨⟨(R u74 Z501 74),Z4664,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),(R (R Z6986 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2341,Z3210⟩,⟨⟨(R u74 Z709 74),Z5135,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1571 27),Z7736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u18 Z2560 18),Z3390⟩,⟨⟨(R u18 Z907 18),Z5760,(R u18 Z907 18),(R u18 Z907 18)⟩,Z1812,Z2799,Z3718⟩⟩,⟨⟨⟨Z141,Z4364,Z141,Z141⟩,⟨Z1244,Z6839,Z1244,Z1244⟩,Z2188,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z557 91),(R Z4756 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),(R (R Z7007 u6 6) u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2382,Z3263⟩,⟨⟨Z755,Z5191,Z755,Z755⟩,⟨Z1629,(R Z7803 u104 104),Z1629,Z1629⟩,Z2636,Z3491⟩,⟨⟨(R u18 Z1001 18),Z5815,(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u108 Z1846 108),(R Z2856 u120 120),Z3823⟩⟩,⟨⟨⟨Z193,Z4516,Z193,Z193⟩,⟨(R Z1330 u10 10),(R (R Z6899 u6 6) u70 70),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2259 108),Z3155⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4827 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1518,(R (R Z7036 u6 6) u70 70),Z1518,Z1518⟩,Z2435,(R u56 Z3282 56)⟩,⟨⟨Z776,Z5375,Z776,Z776⟩,Z1650,(R u56 (R u52 Z2659 52) 56),Z3589⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6064 u6 6) u70 70),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z1901 101),(R u56 (R u52 Z2877 52) 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,Z6536,Z1180,Z1180⟩,(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4600,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u91 Z1392 91),(R (R Z6945 u6 6) u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u37 Z2291 37),Z3198⟩,⟨⟨(R Z669 u69 69),Z5076,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1545,Z7478,Z1545,Z1545⟩,(R u108 Z2480 108),Z3326⟩,⟨⟨Z823,Z5556,Z823,Z823⟩,(R Z1737 u38 38),(R u101 Z2740 101),Z3663⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4276,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1216 56),(R (R Z6716 u6 6) u70 70),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2144 108),(R u121 Z2982 121)⟩,⟨⟨(R u74 Z508 74),Z4684,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1425 91),(R (R Z6991 u6 6) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2351 u38 38),Z3234⟩,⟨⟨(R Z721 u70 70),Z5156,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1586 91),(R Z7742 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2589 u82 82) u116 116),Z3437⟩,⟨⟨(R u91 Z964 91),Z5776,(R u91 Z964 91),(R u91 Z964 91)⟩,Z1817,(R Z2803 u120 120),Z3746⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4420,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1251 u120 120),Z6850,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2198 108),(R u57 Z3106 57)⟩,⟨⟨Z570,(R Z4761 u8 8),Z570,Z570⟩,⟨Z1500,(R (R (R Z7013 u6 6) u70 70) u104 104),Z1500,Z1500⟩,Z2401,Z3268⟩,⟨⟨Z760,Z5271,Z760,Z760⟩,⟨Z1634,Z7836,Z1634,Z1634⟩,(R Z2644 u116 116),Z3536⟩,⟨⟨(R u52 Z1008 52),Z5852,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R (R Z1867 u104 104) u116 116),(R u56 Z2862 56),Z3841⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4532,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1363 27),(R (R Z6922 u6 6) u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2263 108),Z3174⟩,⟨⟨Z608,(R Z4861 u8 8),Z608,Z608⟩,⟨Z1528,Z7140,Z1528,Z1528⟩,Z2443,Z3294⟩,⟨⟨Z784,Z5381,Z784,Z784⟩,Z1654,(R u52 Z2663 52),Z3613⟩,⟨⟨(R u18 Z1106 18),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u101 Z1939 101),(R u57 Z2917 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,Z6546,Z1184,Z1184⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z2954 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4620,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1397 27),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2311 101),Z3202⟩,⟨⟨Z675,Z5085,Z675,Z675⟩,⟨(R u27 Z1554 27),(R Z7644 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2523 121),Z3351⟩,⟨⟨Z829,Z5671,Z829,Z829⟩,Z1761,Z2753,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4304,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,(R (R Z6722 u6 6) u70 70),Z1229,Z1229⟩,(R u108 Z2155 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u91 Z1430 91),(R (R Z6996 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2371,Z3245⟩,⟨⟨Z729,Z5172,Z729,Z729⟩,⟨(R u91 Z1596 91),Z7756,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2593 u82 82) u116 116),Z3446⟩,⟨⟨(R u91 Z973 91),Z5782,(R u91 Z973 91),(R u91 Z973 91)⟩,Z1822,(R u56 Z2811 56),Z3754⟩⟩,⟨⟨⟨Z185,Z4444,Z185,Z185⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6886 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2222,(R u121 Z3132 121)⟩,⟨⟨(R Z590 u44 44),(R Z4768 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,(R (R Z7024 u6 6) u70 70),Z1505,Z1505⟩,Z2418,(R u56 Z3272 56)⟩,⟨⟨Z765,Z5312,Z765,Z765⟩,Z1641,(R u52 Z2649 52),Z3564⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5872,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u101 Z1890 101),(R u56 (R u52 Z2866 52) 56),Z3860⟩⟩,⟨⟨⟨Z334,Z4552,Z334,Z334⟩,⟨(R u91 Z1379 91),(R (R Z6929 u6 6) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2267 108),Z3182⟩,⟨⟨Z621,(R Z4867 u8 8),Z621,Z621⟩,⟨Z1532,(R Z7372 u104 104),Z1532,Z1532⟩,Z2450,Z3302⟩,⟨⟨Z796,Z5403,Z796,Z796⟩,Z1658,(R u52 Z2667 52),Z3620⟩,⟨⟨(R u85 Z1123 85),(R (R Z6090 u6 6) u70 70),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u37 Z1961 37),(R u121 Z2931 121),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19031 ok19031)
