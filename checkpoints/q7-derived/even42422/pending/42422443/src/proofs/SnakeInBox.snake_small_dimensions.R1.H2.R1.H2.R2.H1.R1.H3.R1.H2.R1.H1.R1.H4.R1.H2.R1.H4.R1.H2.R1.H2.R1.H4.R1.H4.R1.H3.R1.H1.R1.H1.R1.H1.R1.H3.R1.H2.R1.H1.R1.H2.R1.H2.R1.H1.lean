import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s26595 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116558702665756) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 9297996777246626889772) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 87970325725196) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906480301) (lf 999889283538616356) (lf 15906480301) (lf 15906480301))) (node (node (lf 918820095354028164) (lf 138551888470140) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1062952877763625100) (lf 9372081019704308629600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 9445795892225754628108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 8560289146082511536176) (lf 16443547861) (lf 16443547861))) (node (node (lf 6862900449933387776138) (lf 14228488236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 17181335680) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 8707854072781503954958) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711701987074490430)) (node (node (lf 8191210140627843104918) (lf 963886878691082264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 8191093033839028895752) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008067021611172) (lf 9445471644047699640352) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3539303))) (node (node (node (lf 1597603) (lf 783718703467708456) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 9297996781644673400884) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794253) (lf 8707601870102859120652) (lf 1794253) (lf 1794253)) (node (lf 16040960233) (lf 130853695766576) (lf 16040960233) (lf 16040960233))) (node (node (lf 221203) (lf 85772107743256) (lf 221203) (lf 221203)) (node (lf 1450033) (lf 846775145632071692) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 8560009904213916385294) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 8781641079862801956934) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830093) (lf 105565599039546) (lf 2214830093) (lf 2214830093)) (node (lf 12953526441) (lf 122057803939920) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 7305649328194964455450) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 432380750814494744) (lf 6862999529118679597084) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 8523341871) (lf 8781496930589865377800) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 8781442900588476366880) (lf 1908841) (lf 1908841)) (lf 3441023))) (node (node (node (lf 13355835527) (lf 1008900883859898412) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 1026937276158738496) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 8191147079233580695564) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 14764703824) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 12953460905) (lf 806241100657721370) (lf 12953460905) (lf 12953460905)) (node (lf 68725987057693) (lf 108861181181966) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1071978764487606352) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 15034024032) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 76974940848136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838113) (lf 8191147086930162090010) (lf 8657838113) (lf 8657838113)) (lf 141304224555201)) (node (node (lf 1008911880453062808) (lf 1135017067730141212) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 8781641045777941495816) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712016073) (lf 1071944679627030560) (lf 16712016073) (lf 16712016073)) (lf 12483387450))) (node (node (node (lf 7379454317793297612932) (lf 1135009370007896122) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 1135030264822464608) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 1062926485121794060) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 140753461313646) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278472) (lf 139648580960286) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 1071955128611618852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053717661) (lf 8117414147233648443406) (lf 139103053717661) (lf 139103053717661)) (lf 141304224653533)) (node (node (lf 88521357615255) (lf 138553498501216) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 7305604282303086018568) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 1071941381092147226) (lf 15772442787) (lf 15772442787)) (lf 3359035)) (node (node (lf 99517413499043) (lf 6862963506918730334248) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695649) (lf 8559928838321111941132) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792429613) (lf 120957285662756) (lf 68726792429613) (lf 68726792429613)) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 1144000076588236828) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1008916279237279788) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 720652911562194956) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1153011673150914596) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1135030260728823904) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 806241099449761800) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 6493947546356924235790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 8117459208518689669180) (lf 991351) (lf 991351))) (node (node (lf 8043618172539877081226) (lf 138550008840236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 108863664291910) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 8781650056275731136526) (lf 140202699612375) (lf 140202699612375)) (lf 140204578824415)) (node (node (lf 18144022470681) (lf 6346436651858344083484) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697964) (lf 9127460872) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808365639) (lf 10738073632) (lf 61029808365639) (lf 61029808365639)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 109962438205480) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826474012186542088) (lf 9298023803242437673012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925315) (lf 103363488743436) (lf 1925315) (lf 1925315)) (node (lf 16040927409) (lf 120958896275516) (lf 16040927409) (lf 16040927409))) (node (node (lf 3557007385) (lf 98966247473176) (lf 3557007385) (lf 3557007385)) (node (lf 35737416605737) (lf 999897532962947084) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967087323) (lf 90169483231246) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 9445732873716808532038) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521677) (lf 125356808634426) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 135805524607056) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 103364428267546) (lf 6510338081) (lf 6510338081)) (lf 70926889394241)) (node (node (lf 123705863954589) (lf 7084387479601361141788) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 8707754990291166740488) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 8560136014899087638560) (lf 66527500738601) (lf 66527500738601)) (lf 10470121500))) (node (node (node (lf 21991843241990) (lf 1144021519279570988) (lf 21991843241990) (lf 21991843241990)) (node (lf 8560081976655523119240) (lf 9298167925027583557696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989263) (lf 8117414146134136815628) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 15972810832) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 123155772080156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1071955127940530202) (lf 1482931) (lf 1482931)) (node (lf 68175962783772) (lf 127552879132686) (lf 68175962783772) (lf 68175962783772)) (node (lf 70926889492541) (lf 1071986461069115472) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 846764701413228684) (lf 16913072252) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 8117197971152999383048) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490593) (lf 8117414153830718210074) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171569856)) (node (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241696) (lf 9445732839631948070920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 9445723845626832846880) (lf 1925227) (lf 1925227)) (lf 1638539))) (node (node (node (lf 122891) (lf 109964048818240) (lf 122891) (lf 122891)) (node (lf 97318390243469) (lf 1135032463845720164) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 8560280119092047478796) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131109) (lf 8117459201921619902512) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730989123072213014) (lf 13289021510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 8560181040999756775438) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104664527037)) (node (node (lf 88521357582479) (lf 138553766936676) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 8781343808202534502408) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 9445723842328297963546) (lf 7047258149) (lf 7047258149)) (lf 3522875)) (node (node (lf 125905692598437) (lf 9297933724652820332584) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 5903651734897633214476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 558506284292014124) (lf 130852890460196) (lf 558506284292014124) (lf 558506284292014124)) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 116561320067102) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1135017068803883052) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 8781370831999322030092) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943847) (lf 8781650068370359042084) (lf 16040943847) (lf 16040943847))) (node (node (lf 2877899257575230226438) (lf 1117019164512288870) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 131403384938639) (lf 990890333439754248) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967193) (lf 8707556835206096961550) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 999907975236288582) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477275) (lf 14228504622) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 999907980940656710) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 9445795893325266255886) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099733975230)) (node (node (lf 53328528793625) (lf 8412471988117571960860) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 130851011411976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608413863) (lf 129753110380576) (lf 128108608413863) (lf 128108608413863)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 8265006138411358617658) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173263921290) (lf 122055186694156) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 17248919729) (lf 140750105870396) (lf 17248919729) (lf 17248919729))) (node (node (lf 3489890322) (lf 14228324376) (lf 3489890322) (lf 3489890322)) (node (lf 35187660783656) (lf 1112497969141694478) (lf 35187660783656) (lf 35187660783656)) (node (lf 14967070931) (lf 8117306060842591354894) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 9445804931310846591046) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 139650460008506) (lf 6241624093) (lf 6241624093)) (node (lf 11585104751533025091634) (lf 999920075568562268) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510321745) (lf 122056126218266) (lf 6510321745) (lf 6510321745)) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 954868684588318748) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 999873890375827464) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659657) (lf 8191246169420499304480) (lf 128108608659657) (lf 128108608659657)) (lf 11275427880))) (node (node (node (lf 2684551177) (lf 1116999921649516590) (lf 2684551177) (lf 2684551177)) (node (lf 33538393350181) (lf 117661972889686) (lf 33538393350181) (lf 33538393350181)) (node (lf 663630) (lf 8117459182130410602508) (lf 663630) (lf 663630)) (node (lf 2023651) (lf 129757136912476) (lf 2023651) (lf 2023651))) (node (node (lf 204809) (lf 139648446742556) (lf 204809) (lf 204809)) (node (lf 1482805) (lf 1112519960582537248) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 7305703364793423233038) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 9445732885811436437596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651873420) (lf 15302557796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 5682236760618164142088) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 8191246166121964421146) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424553)) (node (node (lf 55528357437477) (lf 9150611967044938924060) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 5903597691702104670220) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 8707908125872637149216) (lf 8255299691) (lf 8255299691)) (lf 14362435670))) (node (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 1026938377012543574) (lf 130304007577741) (lf 130304007577741)) (node (lf 16376365269) (lf 8560289126291302236172) (lf 16376365269) (lf 16376365269)) (node (lf 7852564533) (lf 990888681219424304) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421711769747) (lf 126455112319016) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 14765416540) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 990869989521752078) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 122608365609119) (lf 6420169582758764707864) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 6936696422425988169736) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 8781713113267584204826) (lf 130307497681061) (lf 130307497681061)) (lf 3522881)) (node (node (lf 125906229502117) (lf 1026930677478359080) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 6936669403027247153164) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 8117360116132747804708) (lf 15906726061) (lf 15906726061)) (lf 774704907143184412)))) (node (node (node (node (lf 1335435) (lf 1144001176099864606) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 9298167914032467279916) (lf 15503515783) (lf 15503515783)) (node (lf 647179) (lf 738667310071709708) (lf 647179) (lf 647179)) (node (lf 16040911023) (lf 120958090969136) (lf 16040911023) (lf 16040911023))) (node (node (lf 95668115988618) (lf 1144050654123114616) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071953480082833550) (lf 1112473779751305228) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (node (lf 8121131113) (lf 1153030364848586822) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241361947) (lf 13423247412) (lf 6241361947) (lf 6241361947)) (node (lf 12953526453) (lf 1153057307581481030) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530088606) (lf 720660608143589402) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841401)) (node (node (lf 53330676293661) (lf 6862963500321660567580) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 8117360100739585015816) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 792721500716531744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 878304193461829676) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 9298167921729048674362) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 140746884644876) (lf 5436465223) (lf 5436465223)) (node (lf 140753462198448) (lf 127556637229126) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10671562903) (lf 92369446043676) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 1153057303823384590) (lf 12953460911) (lf 12953460911)) (node (lf 16846119067) (lf 8781388847497343172622) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 1071977664975962192) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682651) (lf 138551351017536) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 1153057310131617900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555735073) (lf 6936768489915630878746) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751841)) (node (node (lf 864779649745649816) (lf 9150449837458353291292) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 1152996279988125704) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 990879885126402080) (lf 16712016101) (lf 16712016101)) (lf 11678081070))) (node (node (node (lf 110512261243017) (lf 1026927929504596020) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 136353670561912) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107619411) (lf 9445624755439914237964) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 130856782774366) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635278472) (lf 123155906297886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859493557) (lf 806241101328810020) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709890928797) (lf 8560081961807954444302) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 9445795937305731367006) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 136353804124246) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 8117206978352254140424) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 990876586591518746) (lf 15504023779) (lf 15504023779)) (lf 3391797)) (node (node (lf 450388552992489509) (lf 9150449838557864919070) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 106115557105825) (lf 7305550241306580729868) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040943843) (lf 96768029491236) (lf 16040943843) (lf 16040943843)) (lf 15301959780))) (node (node (node (lf 24191134965770) (lf 14228717763) (lf 24191134965770) (lf 24191134965770)) (node (lf 130304812884109) (lf 1135032464651026532) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038389123694614) (lf 8707908114877520871436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 8191345257408394657840) (lf 16712114357) (lf 16712114357))) (node (node (lf 120407060603027) (lf 98967589650476) (lf 120407060603027) (lf 120407060603027)) (node (lf 1466519) (lf 16577790056) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1071934784022380558) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 122606218043535) (lf 954857689203441688) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 8781370829800298774536) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074085041039229092) (lf 738678305187987488) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845)) (node (node (lf 8412490009117514285188) (lf 6862999537914772619308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 8707556834106585333772) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 8191246171619522560036) (lf 15906676941) (lf 15906676941)) (lf 864776899690758172))))) (node (node (node (node (node (lf 286727) (lf 116561320050716) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 900825490133614636) (lf 3154452519) (lf 3154452519)) (node (lf 963880284776317062) (lf 6493974566855176880140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590605) (lf 1044925280483409956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 138552693776508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 806221308240166920) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 9445804899425009385484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 8707863098672456384560) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043492070650799079562) (lf 123156845821996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 17181892736) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 8781641049076476379150) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985951)) (node (node (lf 8191210140627843104910) (lf 1008922874964869144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 96766150443016) (lf 103915996946589) (lf 103915996946589)) (node (lf 1892455) (lf 96767761055776) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 878300894658461736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 954868686198931508) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925325) (lf 8781388846397831544844) (lf 1925325) (lf 1925325)) (node (lf 17248936173) (lf 140749300564016) (lf 17248936173) (lf 17248936173))) (node (node (lf 10403111059) (lf 86871619387416) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 1112497969007476748) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 8707583856803861233678) (lf 6376087635) (lf 6376087635)) (node (lf 1153058410315284664) (lf 9445723866517553774662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093911069) (lf 13423296570) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 135804584968272) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 738675006653104154) (lf 53332690051105) (lf 53332690051105)) (lf 70927023611969)) (node (node (lf 432380750814478360) (lf 7084360458003596869660) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 8523341855) (lf 891787498379329544) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 7305757417884556427296) (lf 66527500755045) (lf 66527500755045)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 1026927928967725100) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1135023667215827008) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 8560081960708442816524) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 14898937936) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 105563585773596) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 891811142845382682) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68176164135002) (lf 9530114062) (lf 68176164135002) (lf 68176164135002)) (node (lf 9372081034554964132026) (lf 1153043558988234832) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682637) (lf 15302459492) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 6936606350433440595976) (lf 1548349) (lf 1548349)) (node (lf 70925010214945) (lf 8560081968405024210970) (lf 70925010214945) (lf 70925010214945)) (lf 17249018049)) (node (node (lf 2617548835) (lf 1008922875233304604) (lf 2617548835) (lf 2617548835)) (node (lf 70922862469153) (lf 9445723832432693313544) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638012073) (lf 1153009474127659040) (lf 15638012073) (lf 15638012073)) (lf 13087752250))) (node (node (node (lf 900812294652502150) (lf 1135014320964337722) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 1144037464077221984) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 1071933684510752780) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 7305757426680649449520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165808427144) (lf 94569274638376) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098981675520925874) (lf 1153019921904435236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053652125) (lf 8781496933888400261134) (lf 139103053652125) (lf 139103053652125)) (lf 141304224653501)) (node (node (lf 88521357615247) (lf 139653010145376) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 693629114774667272) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 1153006175592775706) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440955)) (node (node (lf 125906229436579) (lf 7084324435803647606824) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 8707502790911056789516) (lf 141300197630113) (lf 141300197630113)) (node (lf 68177036656740) (lf 122056797306916) (lf 68177036656740) (lf 68177036656740)) (lf 16912572540)))) (node (node (node (node (lf 1335429) (lf 1144021518205829148) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1026930677746794540) (lf 11745435815) (lf 11745435815)) (node (lf 15570903238) (lf 8117288045344570212364) (lf 15570903238) (lf 15570903238)) (node (lf 567514583058399310) (lf 8191345250811324891172) (lf 567514583058399310) (lf 567514583058399310))) (node (node (lf 351297264616030214) (lf 1144037459983581280) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 105015240155279) (lf 891811141637423112) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967255) (lf 7305604285601620901902) (lf 8120967255) (lf 8120967255)) (node (lf 1040503) (lf 8191246184813662093372) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 135802974240838) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 9445732842930482954254) (lf 122610245099679) (lf 122610245099679)) (lf 140203773386943)) (node (node (lf 35736342749213) (lf 7084306414808068325404) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697948) (lf 120955406614536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 120957017227296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249))) (node (node (node (lf 90169349832837) (lf 1008898684836642856) (lf 90169349832837) (lf 90169349832837)) (node (lf 89464347826477860678582280) (lf 9298167918430513791028) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925339) (lf 108861046964236) (lf 1925339) (lf 1925339)) (node (lf 17248936113) (lf 122058407919676) (lf 17248936113) (lf 17248936113))) (node (node (lf 28589181566994) (lf 102264782405656) (lf 28589181566994) (lf 28589181566994)) (node (lf 288257317273960488) (lf 1071955127001006092) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 14832853203) (lf 6936714440123032567822) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 9445777909713082318918) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384602653) (lf 126456320278586) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 135805658841168) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 108861986488346) (lf 70925010329681) (lf 70925010329681)) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 900822190524940316) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 8781541966586139164680) (lf 17114341567) (lf 17114341567)) (node (lf 65977744932964) (lf 8781496943784004911136) (lf 65977744932964) (lf 65977744932964)) (lf 13087506460))) (node (node (node (lf 1610686470) (lf 864786795295408174) (lf 1610686470) (lf 1610686470)) (node (lf 8560118009301034123400) (lf 9371954901322555981888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731087) (lf 8560136003903971360780) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 17180917840) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 125354795368476) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 806234503990509600) (lf 1532083) (lf 1532083)) (node (lf 68176164134940) (lf 129751902421006) (lf 68176164134940) (lf 68176164134940)) (node (lf 70926889361469) (lf 1153051255569743952) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 990879889489084556) (lf 17047289982) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 8190984947447971807240) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474209) (lf 8781496940485470027802) (lf 141302345474209) (lf 141302345474209)) (lf 3547567)) (node (node (lf 1017911383462019235) (lf 9298167905236374257692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 8781713103371979554824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 8707863089876363362336) (lf 7449976939) (lf 7449976939)) (lf 1638595))) (node (node (node (lf 221195) (lf 109964250579008) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 1144039663100477540) (lf 130304007577765) (lf 130304007577765)) (node (lf 14765695186) (lf 8707854071681992327180) (lf 14765695186) (lf 14765695186)) (node (lf 8121131061) (lf 8191246178216592326704) (lf 8121131061) (lf 8121131061))) (node (node (lf 3320549056651515281418) (lf 13423149096) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 1515699) (lf 16577511494) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 8707754993589701623822) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104127525053)) (node (node (lf 122606352326807) (lf 138555109113976) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 9445426594857286320136) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 8707863086577828479002) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 99517145063557) (lf 900822191330246696) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933595480224) (lf 6051225687487578062860) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68177036607532) (lf 140748495257636) (lf 68177036607532) (lf 68177036607532)) (lf 116561320017944)))) (node (node (node (node (lf 1335431) (lf 1008893187278503966) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1144024268058640428) (lf 15503515811) (lf 15503515811)) (node (lf 15570903176) (lf 9445453618654073847820) (lf 15570903176) (lf 15570903176)) (node (lf 17114718443) (lf 103365904662576) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 1135033563021803622) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458745999) (lf 999897532694511624) (lf 131404458745999) (lf 131404458745999)) (node (lf 6443155480) (lf 8781343811501069385742) (lf 6443155480) (lf 6443155480)) (node (lf 2089207) (lf 1044943972181082182) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 123156980039726) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 1112516664597741638) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 9445804900524521013262) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881518900173848766)) (node (node (lf 53330676293663) (lf 8486258964412544385052) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 140746616209416) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599)) (lf 3375485))) (node (node (node (lf 4764852231) (lf 783720902490964012) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 9298023806540972556346) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 127552744914956) (lf 15906611405) (lf 15906611405)) (node (lf 17248886961) (lf 13288210502) (lf 17248886961) (lf 17248886961))) (node (node (lf 3489890328) (lf 123155503644696) (lf 3489890328) (lf 3489890328)) (node (lf 11879702701) (lf 135799216144398) (lf 11879702701) (lf 11879702701)) (node (lf 16846151899) (lf 8191093037137563779086) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 999920069864292432) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 13423345728) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 1112518865097424988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838173) (lf 129752707727386) (lf 8657838173) (lf 8657838173)) (lf 17249067233)) (node (node (lf 123705863938201) (lf 7896071240443822080028) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1044909887320621064) (lf 12819226783) (lf 12819226783)) (node (lf 15638257865) (lf 8707755003485306273824) (lf 15638257865) (lf 15638257865)) (lf 13087604776))) (node (node (node (lf 110511187370119) (lf 1135014320159031342) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 123159531028576) (lf 26941055082509) (lf 26941055082509)) (node (lf 6443114574) (lf 8191246158425383026700) (lf 6443114574) (lf 6443114574)) (node (lf 2023635) (lf 130856648556636) (lf 2023635) (lf 2023635))) (node (node (lf 2214797321) (lf 95668115193886) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 1153057305031344160) (lf 4094074917) (lf 4094074917)) (node (lf 121510733455517) (lf 792711605111881742) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 8781713149551467921500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 16644735096) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 5903597689503081414664) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589668512) (lf 8707755000186771390490) (lf 140752589668512) (lf 140752589668512)) (lf 3457321)) (node (node (lf 55528894308389) (lf 9150620974244193681436) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744801) (lf 6051171644292049518604) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960235) (lf 9445777888822361391136) (lf 16040960235) (lf 16040960235)) (lf 14362894422))) (node (node (node (lf 1155085) (lf 1135012668542779456) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1117010369560117334) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 8707863078881247084556) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 999895880608383024) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 14899634270) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 999877188910710798) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513899808129212)) (node (node (lf 87421577519247) (lf 7084252369413516525592) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 720650712538939400) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307766132901) (lf 9445795899922336022554) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)) (node (node (lf 125906229436549) (lf 1035937876733116456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 8191147092427720228900) (lf 139104127639781) (lf 139104127639781)) (lf 878296495806578716)))) (node (node (node (node (lf 1597579) (lf 1144021518340046878) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 9150593962542034059310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 8117306059743079727116) (lf 876635) (lf 876635)) (node (lf 17114718383) (lf 122057602613296) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206178758790) (lf 1144050657881211000) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 806234502648332300) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376104027) (lf 6936696425724523053070) (lf 6376104027) (lf 6376104027)) (node (lf 8658034793) (lf 8191345269503022563398) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537051025421) (lf 14228553780) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 120952453726259) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 8117288053041151606810) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 53330676293657) (lf 9297933718055750565916) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 8191147077034557440008) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 8117360113933724549152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 864785695783780396) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 1008916280579457088) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 7305703363693911605260) (lf 6376005711) (lf 6376005711)) (node (lf 140753462165680) (lf 129755660517446) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10268893319) (lf 94568469331996) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 806234503587856410) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029675162) (lf 9445471634152094990350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 1153042459476590672) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186381) (lf 139650862661696) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004373065261234) (lf 5239505895649074839560) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313249) (lf 7305703371390492999706) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751809)) (node (node (lf 1008894837821505688) (lf 9298023790048298139676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738356260913) (lf 8191345235418162102280) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241481) (lf 999887084515360800) (lf 15638241481) (lf 15638241481)) (lf 13087653934))) (node (node (node (lf 756688309476966532) (lf 1135014320561684532) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 1035945575461994582) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 990868890010124300) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 140753058660456) (lf 2056371) (lf 2056371))) (node (node (lf 87971199107208) (lf 125354929586206) (lf 87971199107208) (lf 87971199107208)) (node (lf 134702591025317) (lf 846775147242684452) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218701) (lf 8707655914397899292686) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 9445804944504986124382) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52229017165839) (lf 138552827412566) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 8781289765007005958152) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 999883785980477466) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 95119098552483) (lf 116561655611422) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728417) (lf 639588118269378572) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846282987) (lf 103365099356196) (lf 16846282987) (lf 16846282987)) (lf 15302418532))) (node (node (node (lf 24191134965770) (lf 136352864755832) (lf 24191134965770) (lf 24191134965770)) (node (lf 846773498580074636) (lf 9298185957018279116896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976631495) (lf 8781695091172493295628) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8560280138883256778800) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 15839158380) (lf 1564839) (lf 1564839)) (node (lf 3542202753600629358622) (lf 1152999578523009038) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 70927023726687)) (node (node (lf 122608365592719) (lf 8265006119719660945432) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 7305649318299359805448) (lf 106115557138589) (lf 106115557138589)) (node (lf 1062977070778040484) (lf 8117306070738196004896) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457381)) (node (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56080865017927) (lf 8781343810401557757964) (lf 56080865017927) (lf 56080865017927)) (node (lf 15906676909) (lf 8560181053094384680996) (lf 15906676909) (lf 15906676909)) (lf 878307490923020316))))) (node (node (node (node (node (lf 1106053) (lf 1008892087766876188) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 8265006130714777223212) (lf 6912548903) (lf 6912548903)) (node (lf 1035937878814244998) (lf 6936696424625011425292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127393965) (lf 1062939679261327396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707914) (lf 1144031966183538774) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060943) (lf 806229004821676040) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108003719927611542) (lf 6051225688587089690638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 8781650074967428808752) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539944263818) (lf 125355869110316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023575) (lf 990890336124108848) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 9445723835731228196878) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887647)) (node (node (lf 8191210140077751713934) (lf 1026937273474383896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 103363220307976) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616163) (lf 103364830920736) (lf 61029942616163) (lf 61029942616163)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 864783496760524840) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 8265006135112823734324) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679499) (lf 9445471633052583362572) (lf 1679499) (lf 1679499)) (node (lf 16040960177) (lf 108864268189756) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 98415686582284) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255168603) (lf 8781370833098833657870) (lf 8255168603) (lf 8255168603)) (node (lf 1121531563521933496) (lf 8707863110767084290118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241394717) (lf 14228602938) (lf 6241394717) (lf 6241394717)) (node (lf 16711688377) (lf 135805256138832) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 8117306067439661121562) (lf 6510338129) (lf 6510338129)) (lf 70926889590881)) (node (node (lf 88521357631641) (lf 9150395794262824747036) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 8117459179931387346952) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 8117414157129253093408) (lf 57731273498665) (lf 57731273498665)) (lf 10201686040))) (node (node (node (lf 13356032135) (lf 1135001673426501676) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 9298122889031309770816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181903) (lf 8781442889593360089100) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 15570108496) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 13423050780) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 98416626106394) (lf 434227) (lf 434227)) (node (lf 52782799994908) (lf 120955809267726) (lf 52782799994908) (lf 52782799994908)) (node (lf 2072701) (lf 1062977062656868432) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 15436677222) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 7305541231908302716936) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490653) (lf 8707655920994969059354) (lf 141302345490653) (lf 141302345490653)) (lf 141303956119745)) (node (node (lf 11208532131) (lf 1135023664799907868) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 8707863076682223829000) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136904835670185) (lf 8191345248612301635616) (lf 136904835670185) (lf 136904835670185)) (lf 12886040640))) (node (node (node (lf 900812294652502148) (lf 1144016569262653498) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068532865974057410596) (lf 1035953272043389028) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14698569875) (lf 1152998479011381260) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 8117414165925346115632) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 12013928496) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 8117459183229922230286) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224522429)) (node (node (lf 105014166282395) (lf 126459138850916) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 8191047997842755108872) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 8560280126788628873242) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 99517413531813) (lf 900814494748737576) (lf 99517413531813) (lf 99517413531813)) (node (lf 7121298999747529801888) (lf 8781289767206029213708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930498072620) (lf 127554355527716) (lf 59930498072620) (lf 59930498072620)) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 837756401438113822) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 1035937877001551916) (lf 11342766215) (lf 11342766215)) (node (lf 13490503816) (lf 8191075021639542636556) (lf 13490503816) (lf 13490503816)) (node (lf 499957839600140334) (lf 8707854084876131860516) (lf 499957839600140334) (lf 499957839600140334))) (node (node (lf 351306060709052422) (lf 1144037463741677664) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 131404458762415) (lf 74772159815688) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272537) (lf 693632413309550606) (lf 6510272537) (lf 6510272537)) (node (lf 974951) (lf 8781541995173441486908) (lf 974951) (lf 974951))) (node (node (lf 2214830107) (lf 105564793733166) (lf 2214830107) (lf 2214830107)) (node (lf 8120639541) (lf 990900781685899334) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 8707908115977032499214) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106334)) (node (node (lf 53328528793629) (lf 900812294920142876) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401632412) (lf 122054918258696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214782563297027211302) (lf 122056528871456) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1026927928699289640) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 9298185932829023305780) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794187) (lf 9395896332) (lf 1794187) (lf 1794187)) (node (lf 17248919785) (lf 129754989428796) (lf 17248919785) (lf 17248919785))) (node (node (lf 1879244818) (lf 105563317338136) (lf 1879244818) (lf 1879244818)) (node (lf 26941122248744) (lf 1112519959240359948) (lf 26941122248744) (lf 26941122248744)) (node (lf 16846135515) (lf 7305649321597894688782) (lf 16846135515) (lf 16846135515)) (node (lf 8523833435) (lf 8781713137456840015942) (lf 8523833435) (lf 8523833435))) (node (node (lf 4093878285) (lf 136351925076026) (lf 4093878285) (lf 4093878285)) (node (lf 9150449853405299277976) (lf 140749501890640) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689952801) (lf 10335420442) (lf 53332689952801) (lf 53332689952801)) (lf 17249067261)) (node (node (lf 123705863954585) (lf 9297996768450533867548) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 9445624753240890982408) (lf 12819325103) (lf 12819325103)) (node (lf 57731206381608) (lf 891800692518862880) (lf 57731206381608) (lf 57731206381608)) (lf 10604339230))) (node (node (node (lf 2684428294) (lf 878307492130979886) (lf 2684428294) (lf 2684428294)) (node (lf 8560118009301034107016) (lf 9298185939426093072448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6443114574) (lf 8781496932788888633356) (lf 6443114574) (lf 6443114574)) (node (lf 2007219) (lf 122060555403356) (lf 2007219) (lf 2007219))) (node (node (lf 2214797321) (lf 136349911810076) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 12013797408) (lf 1466531) (lf 1466531)) (node (lf 123709890978005) (lf 130851414065166) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 8707863122861712195676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 14363033686) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504365) (lf 8707493781512778776584) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668572) (lf 891797393983979546) (lf 140752589668572) (lf 140752589668572)) (lf 3383707)) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 9445795890026731372552) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315742819) (lf 8781650066171335786528) (lf 7315742819) (lf 7315742819)) (lf 1736843))) (node (node (node (lf 1155211) (lf 1008911878976176192) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 1117019164847833190) (lf 103915728511117) (lf 103915728511117)) (node (lf 16376307922) (lf 8781641047976964751372) (lf 16376307922) (lf 16376307922)) (node (lf 8389566565) (lf 8560181059691454447664) (lf 8389566565) (lf 8389566565))) (node (node (lf 3320675157441081655306) (lf 123156577386536) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 1564857) (lf 1466448) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 8781541969884674048014) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345131228)) (node (node (lf 105014166282383) (lf 139654620758136) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 87970057289736) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 8781650062872800903194) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 125906229469349) (lf 954865386858692648) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933327044768) (lf 84671790792716) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726117) (lf 7305703376888051138596) (lf 15906726117) (lf 15906726117)) (lf 1134990678310223896)))) (node (node (node (node (lf 1597575) (lf 1116979578335592478) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 8412724198492798189612) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 90169349013516) (lf 745551) (lf 745551)) (node (lf 16040943791) (lf 108863462883376) (lf 16040943791) (lf 16040943791))) (node (node (lf 86871016292486) (lf 1135043454868357240) (lf 86871016292486) (lf 86871016292486)) (node (lf 855780697969049742) (lf 1071955126732570632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8053768216) (lf 6051252710184853962766) (lf 8053768216) (lf 8053768216)) (node (lf 2023655) (lf 1062958370958999622) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 102266661453876) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 1062958375723958342) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479582) (lf 87971265249306) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9408965512754617893054)) (node (node (lf 35736342732825) (lf 9150341751067296202780) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 7305703361494888349704) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526567) (lf 140748226822176) (lf 131407143526567) (lf 131407143526567)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 878300894926897196) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 1026937275756085306) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738445) (lf 129751768203276) (lf 14832738445) (lf 14832738445)) (node (lf 140753462198504) (lf 120959567364166) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 2080579607) (lf 125354526933016) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 1112518859862933518) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8560027918612425900046) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 1044956066809086032) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 123158187999296) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 1062971569863491678) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321697) (lf 130852219371546) (lf 6510321697) (lf 6510321697)) (lf 17249067201)) (node (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 1062924286098538504) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 8781541979780278698016) (lf 15638257833) (lf 15638257833)) (lf 11543863340))) (node (node (node (lf 110511187370117) (lf 116561320247348) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 125358554284132) (lf 59926672416805) (lf 59926672416805)) (node (lf 6443114574) (lf 8707754992490189996044) (lf 6443114574) (lf 6443114574)) (node (lf 2023603) (lf 140752253354076) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 14228373534) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337380) (lf 12013830180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766813) (lf 8117360104038119899150) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 9445795936206219739228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 16913170556) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 78074452492296) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589652128) (lf 8781541976481743814682) (lf 140752589652128) (lf 140752589652128)) (lf 3522857)) (node (node (lf 55528894341157) (lf 9372062967922403770396) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 78074720927756) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726115) (lf 9445795903220870905888) (lf 15906726115) (lf 15906726115)) (lf 15033524320))) (node (node (node (lf 1879154698) (lf 1135014321366990912) (lf 1879154698) (lf 1879154698)) (node (lf 130304812884133) (lf 1117015867118256224) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054867) (lf 8781650055176219508748) (lf 6376054867) (lf 6376054867)) (node (lf 16712114405) (lf 1044931877553176624) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 16577708126) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1044913185855504398) (lf 53332690001951) (lf 53332690001951)) (lf 9335178535360133824700)) (node (node (lf 105014032031887) (lf 954848893110288408) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 8191075019440519381000) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 90170691190816) (lf 134706081079461) (lf 134706081079461)) (lf 3408215)) (node (node (lf 6641602578041397330052) (lf 1117002670025932840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 693631313797922828) (lf 1859779) (lf 1859779)) (node (lf 139104127639725) (lf 8117414159328276348964) (lf 139104127639725) (lf 139104127639725)) (lf 837755301926486044)))) (node (node (node (node (lf 1335443) (lf 774711504212951080) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 7084387492795500675124) (lf 1384489) (lf 1384489)) (node (lf 58280156708874) (lf 8191093036038052151308) (lf 58280156708874) (lf 58280156708874)) (node (lf 131407411994799) (lf 127555160834096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 1144052853146370172) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 12013633548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241869907) (lf 8117288046444081840142) (lf 6241869907) (lf 6241869907)) (node (lf 113643749955258445950943288) (lf 8560280150977884684358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 123157382692916) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 120958292295760) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 8707583863400931000346) (lf 6510338141) (lf 6510338141)) (lf 70927023841345)) (node (node (lf 432363708182921240) (lf 900815593455075356) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 4228341791) (lf 8781442887394336833544) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 8191147090228696973344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3383707))) (node (node (node (lf 10134610055) (lf 109962706640940) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 1026930679088971840) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 792710505600253964) (lf 7449747535) (lf 7449747535)) (node (lf 140753327947952) (lf 130855172161606) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 14429659287) (lf 95667980976156) (lf 14429659287) (lf 14429659287)) (node (lf 11879686313) (lf 12013748250) (lf 11879686313) (lf 11879686313)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 1044957166320730192) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 1736904) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 5682227753418909384712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838161) (lf 792718202181648410) (lf 8657838161) (lf 8657838161)) (lf 17249050849)) (node (node (lf 1008911880453079196) (lf 9371810766343270563868) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221944865) (lf 8560280116893024223240) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638241449) (lf 1044923081460154400) (lf 15638241449) (lf 15638241449)) (lf 12080734260))) (node (node (node (lf 900803497552822404) (lf 1144021519816441908) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 1026943873765376096) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 999876089399083020) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 130857722298476) (lf 1859795) (lf 1859795))) (node (node (lf 101165808427158) (lf 136350046027806) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702859460773) (lf 891802890870874148) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890863261) (lf 8781442890692871716878) (lf 123709890863261) (lf 123709890863261)) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 139652339056726) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 84671522357256) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 1044919782925271066) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 99517145063587) (lf 1117009266424610846) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 8117206980551277395980) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764565946594) (lf 108862657576996) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 15436636262))) (node (node (node (lf 95118293049477) (lf 136352865214584) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877965025444) (lf 9298276029010826690656) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609976631447) (lf 9445777877827245113356) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549845) (lf 8707854091473201627184) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194820755) (lf 105564659515436) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564823) (lf 16577822828) (lf 1564823) (lf 1564823)) (node (lf 4649011904371877330974) (lf 8191345238716696985614) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 115457138711704186634747966)) (node (node (lf 7010483411371519295630) (lf 116561655562264) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 738665111048454152) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099005867797004452) (lf 8707601881097975398432) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408231)) (node (node (lf 8412526040113556504708) (lf 9297969755648862617644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47284235067398) (lf 9445426597056309575692) (lf 47284235067398) (lf 47284235067398)) (node (lf 16980484301) (lf 9445624768634053771300) (lf 16980484301) (lf 16980484301)) (lf 109961632899100))))) (node (node (node (node (node (lf 1138821) (lf 1134992877333479452) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 9298023798844391161900) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575395639430) (lf 7305631306099873546252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 1071946878650286116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980775231620) (lf 1117015862219309152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 12013600776) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553853078) (lf 84671925010446) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040562678857908) (lf 8781713125362212110384) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618171440365453450) (lf 136350985551916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 1071960077420576828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 8707863079980758712334) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543)) (node (node (lf 1318945) (lf 1117009266021957656) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 108860778528776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029942616135) (lf 108862389141536) (lf 61029942616135) (lf 61029942616135)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 878307491728326696) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 8412580087702768582708) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 96766418878476) (lf 1794243) (lf 1794243)) (node (lf 17248936169) (lf 12617121852) (lf 17248936169) (lf 17248936169))) (node (node (lf 945853788618670227) (lf 94568200896536) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416622121) (lf 990890333708189708) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 9445453619753585475598) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315186360) (lf 8781650087062056714310) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 123157785346106) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 129754385449040) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 96767358402586) (lf 8657838175) (lf 8657838175)) (lf 70926889590849)) (node (node (lf 106113677910173) (lf 9297969746852769595420) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 8191246156226359771144) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 8191201133424225517600) (lf 66527500754985) (lf 66527500754985)) (lf 13087473688))) (node (node (node (lf 1122313) (lf 1144008872681259052) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9150593972437638709312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 7305757406889440149516) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 15838576720) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 14228357148) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 1112511164086730778) (lf 483379) (lf 483379)) (node (lf 558499136593936412) (lf 122055320911886) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 70926889492573) (lf 1153049056546455632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 16644636792) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 630578719991365640) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025212065) (lf 8781442897289941483546) (lf 123710025212065) (lf 123710025212065)) (lf 17248821441)) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 8781650052977196253192) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9150634525732254580904) (lf 8707854082677108604960) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 13087801408))) (node (node (node (lf 106507) (lf 1144021520219095098) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 1117018065336205412) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043744303020015894674) (lf 8191345237617185357836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 891809488611885104) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675319574692) (lf 12617932860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8265136760400524181660) (lf 8191246159524894654478) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664527069)) (node (node (lf 122606352326811) (lf 136354743648356) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 8707556831907562078216) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 8707854079378573721626) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 95119098552453) (lf 8264916056523206393896) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595545776) (lf 9445372553860781031436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68177036656684) (lf 129753378816036) (lf 68177036656684) (lf 68177036656684)) (lf 17046790270)))) (node (node (node (node (lf 1138823) (lf 864777999202385950) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 1117002670294368300) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 8707583855704349605900) (lf 127556839325832) (lf 127556839325832)) (node (lf 567514583058202670) (lf 8707863092075386617892) (lf 567514583058202670) (lf 567514583058202670))) (node (node (lf 351306061715726346) (lf 1135032463510175844) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 131403519221903) (lf 74774777298952) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120885273) (lf 8117261024846317568014) (lf 8120885273) (lf 8120885273)) (node (lf 974935) (lf 990900775847329862) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 13423198254) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 1112510067527876678) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 8781713106670514438158) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106302)) (node (node (lf 35736342749209) (lf 8264898035527627112476) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 129751499767816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777095) (lf 127554087092256) (lf 131407277777095) (lf 131407277777095)) (lf 3473785))) (node (node (node (lf 1006706695) (lf 1116999921246863400) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 954868686601584698) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 120955675049996) (lf 1925259) (lf 1925259)) (node (lf 15906709681) (lf 130854501072956) (lf 15906709681) (lf 15906709681))) (node (node (lf 3489857554) (lf 13423018008) (lf 3489857554) (lf 3489857554)) (node (lf 35187660800044) (lf 12013649934) (lf 35187660800044) (lf 35187660800044)) (node (lf 14832853147) (lf 738668409583337486) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 9445795924111591833670) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361933) (lf 138550948364346) (lf 6241361933) (lf 6241361933)) (node (lf 11584834534455804051482) (lf 140754065293392) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 70925010329633) (lf 120956614574106) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 900825489059872796) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 990866690986868744) (lf 12819325087) (lf 12819325087)) (node (lf 65977744916520) (lf 8117459193125526880288) (lf 65977744916520) (lf 65977744916520)) (lf 13087522846))) (node (node (node (lf 21991843241990) (lf 1035935128356700206) (lf 21991843241990) (lf 21991843241990)) (node (lf 1417261) (lf 9298194946625347829824) (lf 1417261) (lf 1417261)) (node (lf 6443114574) (lf 891789697402585100) (lf 6443114574) (lf 6443114574)) (node (lf 2056439) (lf 127558113624156) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 138548935098396) (lf 270361) (lf 270361)) (node (lf 1466515) (lf 1112497970349654048) (lf 1466515) (lf 1466515)) (node (lf 139103322218715) (lf 140747018862606) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 8781650099156684619868) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 15034122336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 8781280757807751200776) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709958095008) (lf 8117459189826991996954) (lf 123709958095008) (lf 123709958095008)) (lf 3490079)) (node (node (lf 29140078370853) (lf 8486529180390187106332) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 9445804897225986129928) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 9445732852826087604256) (lf 8255283307) (lf 8255283307)) (lf 1736899))) (node (node (node (lf 1171595) (lf 1035935129564659776) (lf 1171595) (lf 1171595)) (node (lf 130304812916909) (lf 1008923978503028822) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283858) (lf 9445723834631716569100) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566517) (lf 9445624775231123537968) (lf 8389566517) (lf 8389566517))) (node (node (lf 3320675158540593283082) (lf 125355600674856) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 1515687) (lf 2023504) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 9445624756539425865742) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513900345131196)) (node (node (lf 122606352326799) (lf 139654889193596) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 6493974564656153624584) (lf 106115557187741) (lf 106115557187741)) (node (lf 107598678076773038304280612) (lf 9445732849527552720922) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 99517413499013) (lf 116561655693352) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 6493947545257412608012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16980484331) (lf 792723699739787300) (lf 16980484331) (lf 16980484331)) (lf 756690508633669660)))) (node (node (node (node (lf 1204363) (lf 1134993976845107230) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 9150593961442522431532) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 6936714439023520940044) (lf 876623) (lf 876623)) (node (lf 17114718439) (lf 11811815472) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667109314694) (lf 1135043458626453624) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410598) (lf 806229005090111500) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8053850136) (lf 87970459942926) (lf 8053850136) (lf 8053850136)) (node (lf 2023639) (lf 1071965570347958342) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 105565196386356) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 1112518863621029958) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621446814) (lf 6936696432321592819738) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2105473)) (node (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 792708306576998408) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 7305703374689027883040) (lf 131407143297191) (lf 131407143297191)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 837764098019508268) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 1117009268303659066) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480269) (lf 130851279847436) (lf 15906480269) (lf 15906480269)) (node (lf 130857723297968) (lf 122059079008326) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (node (lf 11879702697) (lf 1071955127135223822) (lf 11879702697) (lf 11879702697)) (node (lf 14698569883) (lf 8707601871202370748430) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 1062970465587003472) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638235) (lf 136352327729216) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001528627387) (lf 1153057309192093790) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010313297) (lf 140747824168986) (lf 70925010313297) (lf 70925010313297)) (lf 141304358772929)) (node (node (lf 123708011454617) (lf 8486367050803601473564) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 1071931485487497224) (lf 17114325151) (lf 17114325151)) (node (lf 128108608430249) (lf 9445624766435030515744) (lf 128108608430249) (lf 128108608430249)) (lf 13087637548))) (node (node (node (lf 110512261111941) (lf 1008905281906409524) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350157) (lf 126458065911910) (lf 33538393350157) (lf 33538393350157)) (node (lf 786513) (lf 8781541968785162420236) (lf 786513) (lf 786513)) (node (lf 2056419) (lf 129757271130206) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349897) (lf 117658348077086) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 16577232932) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218709) (lf 8191147080333092323342) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 8781713150650979549278) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18144022454287) (lf 123159664394326) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 7305550239107557474312) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 9445624763136495632410) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 450384154677518370) (lf 954855490582806558) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 106115557171361) (lf 6493893502061884063756) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 9445804910420125663264) (lf 16846266603) (lf 16846266603)) (lf 15033983072))) (node (node (node (lf 2952896522) (lf 1144019867797536832) (lf 2952896522) (lf 2952896522)) (node (lf 130303739076749) (lf 1144037464882528352) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054855) (lf 9445732841830971326476) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 1071953475720052784) (lf 16712114389) (lf 16712114389))) (node (node (lf 102814874558611) (lf 95669054717996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466535) (lf 15570722920) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1062927584633421838) (lf 69825498701855) (lf 69825498701855)) (lf 9445872510601273245884)) (node (node (lf 122606218076303) (lf 8264843990133075312664) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 8707583853505326350344) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008067021611234) (lf 6493992592248802672672) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 1135017068535447592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 8117261023746805940236) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 891802891542118436) (lf 16980484325) (lf 16980484325)) (lf 878304192388087836)))) (node (node (node (node (lf 1597587) (lf 878296496611885096) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 8264979113515059462196) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679555) (lf 8560027917512914272268) (lf 1679555) (lf 1679555)) (node (lf 1144045712696983726) (lf 129754184122416) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 188435) (lf 1144052856904466556) (lf 188435) (lf 188435)) (node (lf 1071961176664227982) (lf 16577036300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255152219) (lf 8191075022739054264334) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284712) (lf 8707854103567829532742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569883) (lf 138550545711156) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 120954265763920) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 90170288537626) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 432380750814494748) (lf 8264925057125391384604) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 8523341883) (lf 8117414143935113560072) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266164902) (lf 8707655924293503942688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 116561320181804) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1117002671636545600) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 8117360102938608271372) (lf 5436465167) (lf 5436465167)) (node (lf 1007733) (lf 140750776959046) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 98966515908636) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 16577151002) (lf 12953460909) (lf 12953460909)) (node (lf 68725987057755) (lf 103363622961166) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 1062971565098647632) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 14362935382) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 5903588682303826657288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510223393) (lf 8117360110635189665818) (lf 6510223393) (lf 6510223393)) (lf 17249050817)) (node (node (lf 1008911880453079192) (lf 1008916278163537948) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567473) (lf 8707854069482969071624) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835899561) (lf 1062937480238071840) (lf 136904835899561) (lf 136904835899561)) (lf 13087703092))) (node (node (node (lf 900812293645844612) (lf 109964250529850) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 1117015866312949856) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 1044912086343876620) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 140753327095916) (lf 1859763) (lf 1859763))) (node (node (lf 101165338640520) (lf 138549069316126) (lf 101165338640520) (lf 101165338640520)) (node (lf 846777897163571364) (lf 990890335318802468) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218653) (lf 7305757407988951777294) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719069)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 6493947543058389352456) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 1062934181703188506) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 125905424130211) (lf 6641602578033813061672) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695665) (lf 8190993956846249820172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 11006509092) (lf 1941613) (lf 1941613)) (lf 16644137080))) (node (node (node (lf 774704907278172292) (lf 138551888011388) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877965025420) (lf 9372063005305799114848) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609976533143) (lf 8781713105571002810380) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8781641067768174051376) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 13423181868) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023615) (lf 15973376110) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 8560280120191559106574) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634616894)) (node (node (lf 8191075032088930599054) (lf 1026930676404617240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 8117306057544056471560) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260004) (lf 8781388857392947822624) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424615)) (node (node (lf 8412526040113757855876) (lf 7084387488397454164012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56080328089606) (lf 6051252709085342334988) (lf 56080328089606) (lf 56080328089606)) (node (lf 16980484269) (lf 990882084149657636) (lf 16980484269) (lf 16980484269)) (lf 109964250284060))))))
set_option maxRecDepth 524288 in
private def p26595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c3a0818d878e1eb20c4c183030e3e1c0c787a9031a062440687d50f4a15141918f8a831f3e1c0c1801b031e061c0c587e307021cbc1f5418f8306006c7a087e2831710b428a81950a21060e0c1818b031e061c038806f085a05fc28880c50f361f543e2819b01ba1e920c7c01b0fc6063c0c58071030e01bc0bf85050f36060c2818e230e721f7c7c287a48a071c5c7b186911de9063e7c8818b8306006c0c58503031e3dac439418f9c46006c216872d1f0e14643f387210d2e063c3ef8f130fc51cb640c88170e4220543488f13031d140e0c58e23030610b428a8f871026203c39188188317060c2168503030e01c403687d1031615140a541838036061c038806f1e721cb439988731112064c3f68183102d3ce60c38f391eaa006c3f18f6b830e3dac2aa4f399c4615047b7886c9e270cac77a45038a2a1f420cac07100de0ea4062817c83230eac39a83ec803706543ea8503003606443d2401b8fa2140c0ca818700351f460c3807100de05fc7c4419180de061c03881910f5a0ea40be80c5091a1f4200dc323003603723a2c4eb1019006e00d8019000e003c05e8f128a0706540c387d50f8a3db40cd879b0f4a136605c80dc832b13640ca87c489b31d140c385031eee136479c87a889b31ea426c87cc9eef06243d245039eee061c2818f8b87da0bf406e45039eee388c19283230e8a3e1c3ef87a50e321f9c2818f85891e1f423a2c7450f593dde0ca87470f892036038806d1f1a2fbc0948d3e86670b1c07383328f3b0b1c1994745832a061c038806f02fe14143ce87d10f8a0ea43a2817d0fbe02e424787a48f3b061c0ca83c70f891e6e038806f0ed70bc4176817c878f01c40378f76832b061c0ca8e230e3a0f1c7aa87e6878f3e2c3d6431187260e64406875d1031065638b8f8b1f0a061c038806d00de1eb47aa817f09e21f9c34586a91f220e6437f87a50f360654188879d0f521dac0a78343078d3e46038818700de02e40be8f8f85da03727c6c10f022630fa7c5cf850772061c038806d02aa052c0c54f859f0a3e2c2a28e23031e1c7439387e70fbe1a4c78b85c10f913e2e7c28f898f5a3e1e038806f1f0e35040ab8cd69f0f01c4037815902b632227c2c18700e201bc7aa817f0a8a388c38e87e690e33d1c4384f838d220ca43504f81894e05740754f7f85fa0fb27bec1b507d53dee05080ea9ef319dc7974f7787520fb4178817c9eeb12443d24f73818a3dc622d84848ee31dc43b987989edf061c038801b0032001c007806f1eda05fc28783b702fa3c4c3ea819b0f493db63d681930fa9063e3d6818f0f491d863ce87608fdb22240cd87ec9ed7137c0c5c7a903161eb27b4c07100de01b46068be902ba2f423b6c5b50ed93d9e15287b89ecb0c6c1254f638f8a1f7c39087e68edb083c2ce43c58eda0f127b0c3a71ec1211e3488329108d3d8610582b505293d7e34885bf0d413d7634888469eb70c841d582c107cd3d4e0988bf68ebb0ec47a9474b8e961d72386c6930d621c320c5c18b0f893d0626f81b51e813d66164837d063219fc1714f4180e201b47a04f578fc61c9c3e247538f061d4a7aac07100de141c0bf4f5380e23d4616586bd06813d3e6008c2f02262fb27a6c06d057e09fc0368019000e0afc2fd81fb04f50b9e16482e69e7f01c41658f3e9e970b2418c82e29e931d643c54f479e8e2224393886c9e8f1c943958872830702e41db817c82ff05fc17e81829e8b19fc3784f438e961dc279fc3a506711e163488679063e1a823a6c74d0f0a190a3acc7970eb11dbe35e87108ea31dbc3c6875090cb085c30c859e908f19cc350480980e2202440c88471e7e21927a0c381029d3cfe07383531a513cf632d83069e771a0c1724f3980e201b40a54f3785961a4c35e866285c30b2417042e585920b9244cce1f04c2309a44ac89511321c744384331858e0cc279ac72911290a6e358870e85330a6417d829a9e67071410d4f3180020b4c0574f2f88b611b2796c4af02051bde0b28161020e0b2c19d864f060d0b7e16482de8de71bdc32386f29e330b2c35b833e9e2b1a4433a8f188b030b2c19c457b8d223c521f7c6950426157c2cd40e38af619242c040db81c60bc406d43eb87de0bb41f54f2b8d0215da1efc32704950f461ef83d1060d3ca60368277086e00a40414f278642092c792c2fb07cd3c8e19286a6880b0fc42024f218d220ca43534f1f86420c9c0df44718d2e184c21884610a121aec24182fd0e2111ae235864b08e13c76323865908d13c6e1348082849b083c2cf424984920bbc1264f1986521a92789c0b9016e144c2168022930f3c4c4c34f1786561a9a78ac32b0d493c4e4c1898189162602788c06f012d3c3e33a869e9e1b031428783b7090619643884f0b84a601da784c06f012a025c02f805d018a0ecc1938ee89e0f159c2f24f0584460132781c5d308613c0625886629dff1b9c3314efd850a023277dc4b5086101de03380769df3087c77bc03100993bd633986a2811b01a40464ef3844215a40eb4ef1846e017a777c03301193bb611e805e9dd703541834ee98d2a083c183432f858e0d1c1974ee787621af419e4ee5841e166a4c2c49109162612771c20f0b6e10042ce4a7186160b140ea835905a926164c28a711dc302f42414edf8086101a76ec5570b15079e0ed81e70045) (q (ReplayFast.packedGroup 6 0x31826d8c41704b233e45db8c649b5f105c6df8dc304b233e636485e6855f09fc21c82af1c8d2ede12b8f6c855f105c12c82af0bcd2ace22084391d610abe13f8443088a110421c86c51d3610d45598e9b0d8a09fc15784410872390a157c43504b2110c21c84a91b5e13ac6e0810b027a0ef46b080a1088610e41578bb7019a02b2559cab319e633e42548db09d373a6c13f4eb198ba3db46dd4eaf80ee317274dc259088610e420b8e9b18c6189c7838c5e9d37096403b4db38a6a13123e8c0b90fa136be7c581791f8d09fe13f8e249a9f0f9417e80de961b3e2c38285110d2e3dca558c0cf01590abe1578f9c92f7082c14b433b81a20142195c2cb067509fe719827f1f1210fc21e843b15623e7c6a7897b1f5201b4362816f0132025401f803d161a1b3c58b8b151d5a0cac7574b0d82de2c345878ea11d460cae41b82930a921c143a481bf06560c1a6a7ce9b0d9e3a924bdcf89087e2ac47cf897b02aa05dc71d86cf1b5e353c088853f033d25ee7c4843f15623e7c7d4827f1ede25ec6d9879b1d3d25ee3678ea3174a36bc1de843d1d421c141508d550a2a145c2588daf161e121429f80d305e20bf405e83e512f52ac621d843f04fe01b47c486c5054210d455881430702339c7d28f54870312a41c04ab195623e826abc035004a017a6aac51b08ad2ac613f8435087a10fc7c486c5095235546758ab119da1b247d14d55887a09fc7c486c51d6205540bb81791f1a10d46aa8fc71b6e3e646ab4fc78952151438284e50a223dc634b8f709b6b176c2ec8662855f0a0c1574d559b6a35547ccc1111ef53ac67c486c504fe3ac47c6c6c91c753ac67e4843d08763dbc7c684a9086a3ac46da854509d6042c09e8d55019a21c605080ac84ff3e2420b827f1f3238d44388e3a9f8b05bc44e4fa98d921b2c74f4fa780de02627cfcceb0d9e33927cccc550d9e31420cfc3bd033d09fe7c4827f1f323e7c7198fa1887638da7cfcf9f0d8a1064254854709d6042c7e38f9f083210fc7e2843d1f3e10647d086c91f4d3e860b784a9083201e47e54f999f4238cc7cf843b1f313e8613f8f9f1f52151c2108425087e10f47d08ceb1d5a05bc04c8fb98c3614527d0c43f1f3e3ee47c486c9087a10840b78fcb025a3e827e5cc59113a315a7e4cf8b1c7d3e8e67785451b633e2c38284e51ee6144213fcf9f04fe10fc7d1427f9f3e09fc6d88fa3989e3db46d6427f9f3e10647d1827f1f8f01e4627427f9f4609fc6c382a1077a230c1f587470a7e232213fcf9f083209fc7e2c07917b109fe21e8f9f0542361c1de8fc71f8a3e2c1f5827f11f93f1e20c807918ad3f160bb81489b633e7c21d8db118a6049c20c843b00f2314a7e1cea71d2e111c7484ea7887a10ec75340ab814202aa7e0c533098522762a4889c9f7f1c2c28a4fbd804e035c11d80649f7718542184fb980ee2f627dbc6b706753ed61fa86629f6700940404fb1877a0aba7d5c1351f5602027d7c32307c93eb629084c69f5710840814fa980ee313a7d3c07918a93e96042802904f93e8e0968123180d3e867cf841900f13e7e12c825718a93db620c8f6c9ef7106420a8f7a9f3b00d47884f899f12105c2f38e3a8eff1dfc3c687a09f371a5c2424f9980ee314a7cbc06f1eaa001404a4f958a7e115a7c9c4a90a293e46157828301313e365d38bab175a3e2e25487050a8a14527c4ce2504b238ea7c3c53708ad3e1633e86ee9edf01b47b74f7780de3dba7bac53d08ad3dbe01a80949edb049c03c4f6b89be24e27aac43500de3d1e0a180809e8309642f34f398c2618e279ac54308ad3c4e34b86930a313bd62108e658d2e1a4c2884d4385ee197c2cd4d39828a070244ec7050a29225614a861e90ef096c03b487384ce0b0a438c6cf04c6179a41bc3d307c20c1a40cc2cf059a008a40bc5310a7e371240ac16f0a25204e22784150989203e406880f0a4a14c4768480f901a3aec28e8ec2901b149c29e85331d651fd600b8009086e021a3f6c0670fb3048403a47d180be017419380dc8f4b05a40b683068f3714e422b46138c2610c23b7c0c109051d1634983b10edd1c4634987108e830ddc35b86ee8e730ca4125472f85920c74171472d8bf607c413e433985960ce2353c8950d4e21cc38c88768d4f1c84393889c8d4721c47a38f35110d140e17882ed03090f1e7ab87de8703151c2754339875e0ce20c5c3ab07cd062634886a28307060c038818b1c461f8c1c081b5035e06243d487ad07ae0f341e387c105961d741a087e70c9e191c38c86a30fbd0f1e03880e71a4d0e063f1818b1c46060c216842500e201b43ea819b0e360c943f383ab07ce0e0427587a9098230fc08a8d3e8703051470b85371c31066e3ef87250fa9065634883250b821a9a0c7c6910d4d06360c687f506aa1fc20c6c35706d220da0c5c18307b63cfc3f187c10312063c0d387ad0e861f7c0c6818a831f1f543f1842d084a13ac3d484c106ae39920c6c3db03121f5479f87c101ce1ea40d88f7483171f8c038806d1a720d441aa87bd0f6a09ec13f81e503e21ec43ec862d0b52350a0c4cf3f0f8201c40da81af0f521eb41ab80e71a71060e6c1801b80361f8c0c48183030e0e040c583ea831306240c18187032a06340c5c18f0306061c397818b0fa106560c7801b085a10943a28806831f006c3f181890306) (ReplayFast.packedGroup 6 0x13b27d4c143086a02127d2c51d09893e8e01d80228f4336c402d46438c861e8277ec02f1df93e8632c8f9a9f3f07140114f998ed21e8a799c5971e65227625a889c9f23128420e40ed894202840764f8d8b0e0ffa7c0c0271f013e26017804a9f0308dc02d4f7b851e3c427b9c4771d4d3db6017808a9ed70a3c7d34f5f805e02327adc04101353d1e35e83b106553bbe1428eee8f1b05743c68f1b8002022a307c5cb050a183a784c58f08093b76118823f060d3a9e01983fc9567010404a49818efa1de436946f780e21bda3cbc0351e110eee32783ba8f2b10e4228478d80d63e023c4c68508d91c060368f1a8dff12444c0468f8d1a3b722c6c68d0b19162e346858a88f31a3c23c469d8d121a7237ec68b0dfd0e6e345870085ab1a2c37e40ef80d603ba076c06b01d903ae03580ea811f01a404742c5858a0b52048c0690121022e034808a865f0e6c197407b80ce01ea3c1c2cb1f6d1dce55984391d4d1da63b987688eab1dcc3aa46438f1a190a174c78d05d11dee3c1877a8eaf1e0c3ab474f8f2e1d3a3bcc7970f291d7e3cb87788c871e2432142e98ebe0ba2796c07100de05fa791c135010210840814eef888a01a477741958e8606523b6c6950ed91dbe231876e85371a4c14d432986523d7a432c69510c93c5e39a8f5a9e2b01c47964f0d8d263c32787c6911e2d3b963488f0e9dc71a44791424d8d2a0932082c071020904060388100820f01c4083410980e20422203c3f1080d026e037809a9dbf0fc476f434185960d0219fc2cb067d1c5634987148e1f1a4c387410380e2040a233c3f308cd02160368084810f01b4043407f80da01fa352c6910d491a8634886a08d3f1a4434f47138d261c4a053c2cf014d0b8e16482e28b3b1a542ce45998d2a1662538c67114e13b8634a8ee48b371a542cd459f8d2a167a201c3f10805158e1fa856283970b340e54d438d2e3b8a04ac06f0129020e0368082810301b404046558d2e3b82240c6970901122634b848889071a5c24144878d2e121a1cbc6551a850c461cb83108b7f16fc78a4f3980ce045403d4f138d3616ba647c4ad191d3bde06b823f00b5024e03781631e5a06f400880a3079e0f740498ee7850e0c1a758c6fb0c1d2056254854710293abe13080769d3701a4025808b019605540dd4db1806e36c203ac06700e936c601c83069b5f01b421a8f469a33172c3074cf980da10d40a18fb299e7034402541ff84c2376a032c24100c7018c002806483ef07fc00581f6812f01bc01f8291012d323e255866297d3000c0244bb78a52067a559cfc30882110c760424384860c1a527ca4f024e3a6a527cc0902363462522ca45023e04ac68c4a459b7204446ac487580de12d40bb8874936f26dc6028bf1022631224dbc9b7021e04a46a449b79b4a047468b49b3878638c24d8c3f3086112160188484926304c408b8c8e92570b2c77348758206004404a47fb8d761c423bfc2ed052d1cb612b8076867b0b2c1d7833c890b034c02544198832049c088812b17ed106620c8133023e2fa220ccc0b0236346a1ddc6570bb6167430f417d827a05f2157c93b126a1c7c49b427f85960cf204cc6c50bcd01e613f84391c4e09fc7b682af04fe110421c841904fe110421c8e4304fe10e42218e4900f209fc21c887500de3e4203cc06f00f20abc04a800500223eac04c829304fe10e443a844308820efc24283bb077e160415084170e5a179a242c06f012a00f45948ecb0a921c147e2851709621212396c34b06ba23ec48a827d0c3618640f2872d126224ac47389290d161c042d282050efe3b7203cc2af04fe110421c8079083305bc721407984fe1fec220843900f210644b9c12d0262316a20cc419025a317220cc9b11f1625cc20c49b1825a31824b9c875082e33e231cc1bd03760c8c1f34419825a319203cc27f087221d420c897304fe01e421c88750c711846002861080f310e443a84411d5e10e43fd887508323e2c4b9843910ea105c2f3843910ea1064364807918c925ce03c8c6090eb096472347fb8872110c764825900ee318a3c3c45b0cc51dde1128ef6855f09fc21c82af1c4d1d3e3c386428ddf1b3c7a042af84fe3ac4157827f04b218e621c84170bce1b3c7204615802607e2308c01303e90fe63bb874e855f0abc4b9855304fe0abc559851b13620ef41fc8123088a10e467b8daf176a3dbc0aa81771ef6357a1fcc27f088a10e4661827f1362048c13f82af156625cc15083eb13620ef4254843500da10e431c861502aa05dc28286ef0ff626cc21883f90c2226da377c43500da10e426f86ef0d9221d4522843107f2184452746ef9ef6358a30ac3bd09520a841f5843500da3dbc7898bb70ff610c479c86150bb6146404d803d090a192c22d86ef09d92ede1de80db176e2ee406988ac936310e46c4497384fe0abc5598441087215146dd8123087211042a28dbb077a111467984431d82146c6d881550e8e25cc26884cd136125ce2a28dbb086a01b40678f7b1ab604f43fd89730862036c30a8f9c9b630ef42208439088a33cc7b78bb11b5f034c0d14bb78d923daa559cab30a8a10e46d78bb708722acc2a28db11b5d3a6e0888bf4855f09fc1578e9a9edb10e42228cc29d373a6c758c4391c8d3a6e20b82590bce10e43648e4a9567110421c8c5d1d7e096c5594bb7976e))) (q (q (ReplayFast.packedGroup 6 0x32c28d81bea22f032c0dc4231806a08fc11887a5013534e61ec8d38a22b05940dc5113828209b403f5049886a4122888c0a302c2040a887c14100fd443611781c503e941462ba85710cc51d960d48ab28eaf147c828432f87b60f6431d4265854a0cbc13287570ec9420e21e9082a2170c7406f51098082164c2024ea7888a3a9a883c1f903ee071c16e8662a20b10dc13c8084a2070ef415851018942044c07550b5824e01ea3e8c7d11edd3a9e0198ea7011611cc85a4f05805e3c122f7c433085617bc27650ff8d8a178a87ec10b00e943ee04a81bf007a00fc41b50f9818a120a87bc163156543d610f8050a1e705bc5594e8b89521514745501b8086406a83dc13d20f543c605c851288ab14f422a50ef88860ff2876c02f19e543ae1f88430a1d3043c03a50e78082100a1f4c32307d1439605e8f9aa1c7001480f491b85a6246a870c43f21b9437e21c90dd8a7e113a86dc01d03f54366296844ea1af407c02d50d5868e245a869c4451d4d3db60ae8f6ca1a3087402850cf825a343612e807a996b168c4a24a5188ee2942344c689196a159c65b46898ad215b46864317886a051c04342e98d120c5c05a82e8a19301642e18410940f120c24749fb84c627ea500c483080d27fe16582c9219127f60a2838c93f709746f349f993f2281c4fe8345140127e64fc89ff06a227ea4fcc34b06ba27e2866c0bb016e008a7afc43f1ebd432e0a286e509d143260a283db0dca0e2a863c1e50d0d1e36224878ca18b030401150c38b26101a860c6950d26187a85fc68505c931e605f8022983f307c2b68c78a1271aa484986d30ef21e7a187c395054e080c18750bd9e16322285dc033088a024285cc52520a310ec22a4a738cd641423a5c74b0f311d863b0879294df00bc0264987825a01d237fc1171c4d123e4c3848f14e6123453a448f8dfe123c53750b78b9610f420e50b582aa144a277c4a1022636ca274c4e9084213ba859c3b3052d410e0129042a163051c1368084a15f04e478a40ed81da02c41a884c8a15b1b3c2644fc589423f12855c163012942a60b18f769f6f3edc08150a78a4a113a852c531089d428e08e807487970434438430f861e0f2a821c4372085428610285a50451427e0fa81f90b721e1284ec619042e166a3a8c4b502091ad6011881904220c1a1e5c22b0ea20f2a359c6b30d6a10c21d0c3a105a9426e002801303f94266149816d1f4d3c26204803b1e11425e21a814309cd42560208f10a1271aa416a50918e3a29b61cc83c894cf185c3894a658c261c3a4fac6450ca611b24f9c67f0e5d27c653289f513e6168c4f84a6594ce16a42d38a6494cf29b42d28a66a11f3c1c846c41708a1422e21f8450a1131ac43884fad89363eb2843c4a90861421621e8450a10714dc22644bf897e178a840c13d01091c0601487008eb71d4c3ad507f82de06fa049c139012541f62548512a0f712bc2734fc78a8a3f1a83cc143200d41de08e84a1098941d67ac81f6a0e7045403a5071827241a2837c16f012941b60b781bca0d719742ee506982ce06f2833c43f089d3a3629c844e9d171b842724da3887e368a731cf7b007e418a6d1c439087610f46d18e8d1cc6337c745906582de3daa831cf6b051e1e941ee8235058541862a284eaa0bf0c7406e400383ae000c026505d84aa40fa0bcc1790129416e0198445011541667b783b31f39415e0bd8f6ea027041c80981028f2f00ec3cb5049804a412282ac4352091414e29d84caa0a30c3434e504f86020a5a826c0a1156140ae8158f149fbb3f74056504b89d6139c33e86b30cc53f76000804a8d7b02847ee43b18d7a0ec43875049827a0202823c1771edd41163bc86d0a08709c4041504180623e323e8c7d100b940fe2b690168f2f100c3cb8404848708cc121503d888e1072773c0951dce3c4281dc12900e940e601a8f80a06f05e40bd83069dcf0ecc7735035804e00d4778503388c63e6a818c5231fb140be38281550a3140b600080aca05705d421881070d7e0caa814c47b08cd409e0f180229fbb05647ee5025807a00fc18350239e8e1462810c4a102ae03aa80fc01303f540761f88f02a037011418350198892056c04550178b96179280ac5d31df701c477d5013875e1e0a808c31d01c1403e0698f88a01b1484261500b804a0202804c43704ee00a40435007886e09c40424ff38cf23fca7e6c0271f99401633c82e2a00711dc1fd500182de3dda7ffc0970f4a3dda7fec54b09d50fee221858707f53fee2eb85d50cc50b460fa81f90aea0b8a04ec01d013a07d416880ae9ff311dc1fe4eff886610c427585d71dfd3fde64786630bae10c27fac59b0cba120a7c6c4431f193fa62248fe89fe70c7c0c44ff1849223aa7f7c01d03f13fb618f82e28efb12dc331475f8efa1d7c2b749b18dce1b6c64789b10cc53f0e08a8fc29fd704bc03a4fe982ba022a38ac3b10d7a1c527f3c5590b353f9604a803d060d3f8e22d84829fc300940414efd88963bf27efc22500993f7625380ea9fb71a143974fd989361312775c0d71dd53f5e23f80c89fab126c7d24fd38d3629d27e8c67d0de13f3e014826900fd3f3611e805a9f9711ac4aa4fc988be029a7e3c7050a213f16050811901d50cf6360833c818702fc06180229f8702840754fb782ca041c7d9c32b0f0619643238fab88da) (ReplayFast.packedGroup 6 0x163605c830685571e54155449184b23ec2155c1c31f2a301a0e1c03500de0fc41fb920323fe00947b78f9d10321e5c20481c31d0e0fdc7ce803507e201bc01288190f2e10240e18f951afa374411085690b5e42e46e590471a3a115c29884911b8e10d4805810b10e1070e0e18d83004a387429f844d082a105c783824f00fe020c08584351b6638620e1c2831f2a363c2b38d7504aa483c11085e51de6105c2e685cf0b96070c2f582ab03b216bc226858d0e4e0d743358531130147fe61a91ff24063e545ff908d8ada095484685e4a41f08842d65203a40647f2743cd9f0a7e01bc067810d09263514239817722fe101c7418e870c3a45f48c78e7ca41b42e46ce520ba172386a901d20324133e546c85207a172372a901d203208e3dbc0aa83f10fa21024013806f1f2a363c68a8fc51b1610d425480830862093c902c5c91e0d205e2968816a4073e5485c8d8ca40310f486e51ff9f2a300a8fecf951801067e088819ea28305dc8a08108a3f312848fc51fb8b9610728fcc113098947de05c80a31e2944d621a913485270a4c0bd809aa3eb028c08451f38246068a8f8c4af020946e603591b8a3df15b412a85e4a1672acc8599094a3db0ea41f247d1806a00943e8518f886a463a8f5c06f006a009c40c4d1b822a04840978d1aa04f07cc8134fef80123fba8f4cd891c8645f472051e785920b340fe51e58a16101a8f1c25d1bbd05e601e81789c0337fc8be8e00a3c305dc04d80110211477e349869702de14628eec3f1081e1f2a8edc3d907213b9e01f8ee6a3b30a2c7d351d780822acc0b48ee6a3ab1a5434b8041080d474e0b18104a3a310cc2f786069b4b04bc0968da4a39f10f422a51cd825a01ea8dfd1bf1bd1472e145816d0135472602b8062a38f10f421d8ecea38b4254145828721e6010402b8409080a100c03186950caa198477551c3887a10e45d54bc98a3e14dc5e451c187b20f8c71851bf84ba38ba5d3c43908762e9a8decdd70a56373263cc51f0a6e373a11fc695080d015e84a828b1566449401a8241047e31e402b840508060e5c0628ee898f308fc120909505160a1c55983f1224a00d403788190f2e4654203869507de31e28ddc40b00bd3fde2198ff6a373129c20e51b783ee426c15b8f10a36b08d48cc4ea1887a10e475051b38942126c6ad4e558a72150c72a51b18a7214b472651af85920b2c1c751ad859e0b2c0834ed18a5a150c76851ab82ee02528d4c13902c6469e8a08f148efb08ec02d44b989721df28d2c421234710ac30351a18d36125a8cfc67f05c546762098404a33705bc7d3519985ae07da8cbc6470cae15f27f2c7a51fc9465634b80c5060d45be1c480f3072145a621986eb028a0e02758c4471d6131e601a806f1dba015c63c4127824e01d2810c54d03791dc638e87709f23044c8104da780d63e42386c70d1b4d4556336916e94e71c9c8b44265868e0992186c30d14e53dce77291548e0f15243834445888a3dca0ffc26303fd3f5e0218fd6a2ef10dc8bb510d804e4432865c54b219542c621a90b0913b059c44e512f886a44ba8c9c37b22950b861be82e0a17f0c7485f496f817a3dc23b7c6970edd0ca633a8328927725b449d872712dd464617181f6a31f12bc875518d8dc210cc275518b895e04e427551818dd646028aec02722b946260b283cf0379461e6d8805ca30b009403f51838062012a8c0c4af027e13b28bfc43d08a545f60929030a2f7059c25a9179826e040a8bbc279010545d62538fc29de3009c77851739eee42cc7ce51718b0e16b274dc43f214900be0178e9aa1b3133c2184793887643623a6c74d0f261b4a7dac3f31f69459e8278180a09b036c458410d821a4132815c009001a40aa35ec10d0d7941ee13b8606a07b10542274f99819a04947ee4f498cee1a7a746c03108810cf621a907a81ff03fc19e46af887e3a321cfc45b09010cc624d903c85ab0e7c35783311f320b52539d1671e9229ca7fcc437010d3e7e1f880451f3d11062208ff8a12304bc0968b9e9b4f1c4c3a283ab07191dc635487712121345e68b815d1b4d26de35586d2883310644db516f86be1784368516d8cd216a48b5c3150d3945a6189866706961aac1e487718ee21b428b3c66b05890b8618c867f05c145960378c96a2c709846ef5161828a454a8afc019000e457611b81f8a2b701c48a45159876a1c4a37ec6a90df9455e1d68340a2ab00640038ff31e4207ea8a9c6e509d545463428f2ea29f0c6c34181ed05c91a9633c831f0d49453618f867905c1452e3428f4aa2930eb42c049f380e201b44f951478cb21c3a4f9c149036605442168425063a051417189f30d0a13928a2c3f107e64392398c7d70faa008a0c5c3250e62062a6a7c3230362353a8a1c1631e4645060088094a27f19dc2bd47078e0e05c428a513d928e3c3c7908062864f0c9c183513b82c63dba89cc02705ae08ec0fa5137804a443a897c147225d44d609e8086a26712c428851318082008a881c25122053db62248f6ca25f00a48974db58cc636d41fa9086a25f09cc043512d82de3e5a895c31d05bd43d606690f4a253033c0ce51278076017a892c28f1f39448e32c864708d944862148022a23f0a3c84a511d800a01fa51fc723147d185600286149f1b00cc7c6408d8896023288dc03b080915662ac8598a233)) (q (ReplayFast.packedGroup 6 0x276e03c8c2c8f4b39dc8fe8e668eff37fc75c905d1ce11bbe0b78b2316421e92306c0a1022e03aa2c7c16f01350cee2e586ee81d3172c30640798222309c03c833b18fe163c074800500522e0483790b90efd19ae16980b1822e02c2074c33b18fe163c8a18f550cd63d548a1833b18fe163c023816f21e610347078047081a39fc69f8ea10b9603a22c7c9db000a41bc70d8525008e488c23984770b1e38524edc9db21723d548a18e79215635024edcf55008e43cc20689db1c1f14c42358a530a92113420a843909861b1c73749db9eaa3862074c06b08d6034405089db083a03a40564c7f867631fc002802920de42346a2d0b91bc531fe60390b918fe3d54726433b86763514002906f21723a0a6a2d1431eaa35148558e7c86773f74002802920de42e419d8e0e9fbb42e47ee510f887a42927eecf55180e3f72855c5310232204a7eececd18ff41bc0168cf28eff37cc7428d410ada172c2f2877f049e3ea473c4b9d8a3e11025c0c00521552d7e2b6825f1fb911062508119098901e60888c2700f2110463f8b81173a2d7c002906f21722e6a5afd1431eaa2d7c3bf8b98970301e42208c7f221e0014014906f21722e02887c44100f231fc8e1910f214948f67cd8518a3873d54220807918fe2e2a89dc4730a3119ae33590b91a821dfc742466b9cf234fc3358e7e98ff00948a18c7f200242e4698877f1cb131fe85c8cf920023932220cc7f171d01e603c8b832172400470d4079888244ec03c800520de105e85c8b8c80f344ec8e1804100f2429491e4079882e10e48f78078a47b3d545c551c3a17202540aa906f1eaa450c5b28fc5177544ee85c900119f23dbc726815522763f1469842439dd6090c02d444198fe1104002906f012a2f140aa8163087614945b384a7247a13ea220cc7f23862f14920802d008211045d4524198fe3d545df914316ce1f4404a523d88e6163c23b8ba8a3873d545df853121e63a1c5d44c7f99f231fc3ab90011cad31fe8008c7f1d99443e21e843b238643cc5e3407980f22dec139c273221d2e065c0905d178d48d634b86930a2d3f7636785ea98ff1d5c728416d880a2acc2c8816d02d2090c7758062984f309c63f8f41980e30ba63fd2350222114421e843b18fe105c91e8c75102a11cc7ba908d19e603440008051015e12547ee8225061a0d9c7a0523d8222114421d8f75186205bc7c58c3898ff31fc639923d247f301c635523d82de3e2c7ba8c80a477047c2635239895e444291ad235168148de0b190aea46b04448009233a17230c2918c68305c548be7ed82e30cfe13a2916c51b089948ae03783f1212a2acc0b687a50d6a085c908c76f080d2fa601a877d004e484402d83f123aa2acc11791eb0f491df601380d70ef92e561d383e683d342e463941c39dd63f32088c1c303d22e545f48e168157044406682d301552fa65f48d88a41b0efc6e14be99712483472341d7843e2fa40eb520da3e6377c9068f991c81483689792171c4d47f62e58443083947ce2b68255043e000a830c4a11b6539ae3a383ea9c430ef406791f2972b07a46164b6f87561c4a0f4c1c323fa41840f48451087a38820f4d06116de48348308b6f03d2360c68e90dc96df2dbc830922b172a1e546cb4b959e6a2e5486e84391cde3e2c0bb8e6a9b6b1b6436f8db4a45707a46c15183806233ca5cacf99019a460c7344b6fa0c22dbc5ca81e9808207a42c74b95a0c22e545b750df819e25f25cad0df172948a6020858f08e6124a2c7c403080e163c20952098b2e101a830d06124123e548468d74a0c348247ca90612452115c2988d8aa453115c28d84510876105c8428435225e48a46e68dab095209642f386c5244213aa914d12f2452363c7ba86271b2948860859220a453423c913c2591b090cee10f833aa44b10e4852522381a2124a910c0d11fb9347e6f18de91a3e19ae21d866aa43f071c2b1521d880e160c2d6521b8b06101290cc021038e10c435985dca42f048c907ccf300022ac2830cf9516d9301e29884568ebf12a483045c58b96179a2c5c7090d85155e2d282ab8aae1d7c2c541e988e614fc7dd41c383860aac0f485c484fb392482e8dde83d307a49078f6f04fa00d47e680b9180e485682491e883d3483c7b781e904fb09f48f441e9a3d239148248567180e02e40f4520f9b12411c0868d2ca40711dc7ddc0cf092517160e18c2c8557391c0e1c1c30b8a0aaa3e8c1551f891dfe03584a1216d17163bf8f951ede05542e280cb241e05dc90145c584fa3dbc0aa87d1004a00d402d805d0b8a3eec2a7827d1ede0554907846b02e6121c2474fbba08e483a3bfcf95004a00d49088fbb1f3a1dfc06e904f85fa413a7ddc035004a48440658fbb240736346c389818a4a26027ddc7d11ede00d4012921101720374823823d1aae3dbc0aa8f9d006a0094908806f063a480c21a84a90b763eea909c6c90bd53eee0fd80211f75484602e8fcd0815483e13e92039b1647fe7e28d149f630494265477f85de1dfa779c35d06193a1e21c844c9cd7043469d40a38146008a6e8c2c9059a07ea68ec439087639aa0f4c035004a016c21a808303d2402c09e806f1ede301c05f87db03cd301e82c81811edd260623b849284fb009421a900b0106051c13e47d188161f42438c30105de03723cbc23b045e0c1a335c5cb2371) (ReplayFast.packedGroup 6 0x177c0338dfb0ace378c31a8331094a10741f189ff092a128c161821d0b5a39fc2d7858515ba199c3a64dfb9c061e546fd4eb1a3820b0c31982391c121e546fe4e7d811a0a0c7588e7d1f82405c5c38b890b0e03a280bd085208238ca73ec5cb21e62acc0b18e7c9f8342147224eb18aca18cc8428e4a999f47c480b4be9806a472c89291d5212a47242028287072e3baa2b2c07717d2023412782610aca025c5778ddf15da418a2b2c5650e2e333a71bd0f3212a0a3c85b4be9811a15942ef87170c6a0a3c84a919b21721e5471b4a778d9217123acc567043a45c2389c2611bd115962b2875900ee02345f480d50e2e4494800803523961c4c75884bd08d615348e2824f04c6451c91185330df629da2b2c0770eb208e47588fc10aca18a4911ce3d244a39222b2ceb10eb208e47e0840d011a1b1c25e871713fe1594911854d24853f0604686c721e642541478fc11c9242de85c8e589f83098c127808d245615944ff47599d621d6485b86291f8148662b685e89f831b1c7e092188eb31d6475882612481490e2998940a48337749128dde8eb3023484a828f0eb201da439c3d910e5488e11c906f23360acc30a4eb180ee18a47585147806a472c0139001047238ac57a8af307b2090c14382c29d633ac47ba8e489d63488c75890851c813ac62e5823904c6093c38b808d2482451c3b992431d620a0c16183d91c4e4916295844ca487421472151478a8e451a920c5cb011a43cc8d48e7da10a39f2915d1d521e607dc16491d705ae389c71590a7887a429a911c6290eb148667ba8e06a28f41bc40a816f0952466c01e8f9b0a2a0a2c8a3475984c2377c8428de8878b1d641e251f18ada159c6f251278892107285bc6c70b8915fe2bf85c69d2b004c005805c8e5f1a0c397477f8472009c590409da39a38c2046c07704c61dfc8f8809d011a3a543bf908b07b2093c2ef8aef15da445c11b82c30c6a0a2414690b71dd6004c7c050b7804e08dc8ae81f505920b7485b9126a3a7422c7225127804e08dc893477f8efe330a8e1d01b08fe101a757c53708813a5674a8eaea2bf04b47134ccf8bbe18d24ffc5cb0bc51dfe04e8f75199d023603b8261238627fc04691d287f70b241658386811b470c04e808d2116392a046d1c3011a422c72086c70a6604bc265408d847201dc12791c324320f641618283004e2c8431485df028a457c2dd877f005a422c04683faa433098c8f8d08b1c4d457e13383d905860514013915d22be07dc8f381c7038a0b7414f82ff07660eb464781bd071a136c90c43fb9d2e42ec222815507f63b027e0c56d0bd2106c7e051d3a386445e8459116a387330c04e862922873dd48428d12897f2064775409d813a12fc74ac07704c227fe8458dde8d4b34e40a2860b219512fe04e862b0c66177c033868900ee093c1308263197232bc65585cb097e45fc2f18cb10a361b1469c814509d2182e85f91da813b18ac305863307c6009c11b89ff00ee093c13182c32116389c3528e411d2a032c04e50b78ca215da04ec0671c9204bc04e85cb066202b472180a122f634b274ac2371f0242dc03149ff80ee093c1318cc30c66182c11b83e3058633242b380270c56019c65f8e950d4b0f8c2a589ff1a72051486586e501aa035c0de89f523b60e34352878907661d241f9845f1b621d7435a5127a272276a85bc03b0815182e85b860b222f43b45c450aba1560702799c2891e6542de3058cc2a15702e40de460ba116182a776c35d11f13abe7578ca88c1718ac3054e959d2a333425fc5cb22fe12fc85b4e95a10a340a70fc4b902112c862049126961f473471349db9dd61e82346c13300f51a2e7f58e408c17421466644958d161a3430543fd895e04fc2754051a3aa2c3a027cb211c3e2c84027805113b601da028c3fd1642013c74a8eed049e12545c180d11fd601d470c81151a4e014491b821d1fbb002404e449597d20354750849508a13a560278b210fda360a24ac4391c290ff65908e1687f7151c0de40afa0023afc5948b27039a2fa47dc80cb01aa3b2475084471d2a11dc1fd83fd092612540008527015a02bc096830c9d4300d43be802720020fc48ea91eb24552c8602788771642391a69fc0350efd2c86750804f1dda096c69f88772156301c0b78fdd1eb62c8472850aba172395a84cc5471f253f763ca8e3a9f7300d43be8ffe9ddb01dc0274ea1809e21dc3d2804e9d07172c7834e7f8ace45c273ece4318fe34b2737c13923e11e0e24d90ac86e30e941b887829c9b04e425791d29c1f0f0c0d14d4187ea071c01145d1829213a2252c5d1094a1072074c43d01d134fe8428e5c97030c6418349db84c237623d2c7ed1b211dfe0138eec84fb094c6f34273805209ca088c041080a01e684a82172165013e02780790222276c69681d79702450a027cd3f0222276c02780050052009403c809502aa3f147208fa9049e385c5c480d11bbe15b40eb404f8222276c03580791eaa34fc6a08ab31c9a013c3bf84a104fa1e92027cf551c82385c2508f6f1712013c7078e26809f02540168097213205045778aed1bbe3f9410f83d7222e013a726c0790222276c1398d3f1eaa389c72084a11c1f047c8564d41822201e44ed81551eaa3f147204d3f80f2391a63fc4472371309e068811901592c8e2a384a91f7d2c862a384a91f71)))) (q (q (ReplayFast.packedGroup 6 0x2ab45558c7517f602847e283fb1dd6129c63680eb248a042c1188c8294a30b648009043140302bc61690a7186126fe54c8a97060d267654f8a9d060d1836253860c8cd7028433546b5804e2c0a328c543089915960868bfa85b30b6482180af006a02540bb8c01185a1e4c61843fb887a10ec63a439797fe04345f542d9815e410c121cbed021a30020ecc56903b1087608a8d48815f0b642b2821d0386090c057840b156605540b18d331f8a3942057c077049e090c2b286b507b20b6410e81c30482102416180af050e0fec1cb8035239640e40138b031dd50fee58b922516650e5e72892252369090e2b286b507b20b6410e9125028a090c12783fb072e102c8ea91d701ae08c431a43978d6a15941ec81450486093c1fd82d9006a472c800821d03864494120840905861dcc1438397015f02bc8b1439795fa3bac4ce42438aca1ad40a283d905b200d48e59001043a070c8928243081647545599095235205540b48287072e391c77582311ae619448ba8ed68ca310f44ce42438aca1ad40a283d905b2400410e81c3224a10244df82431d5a3b5c29284770926032c03d82310ca204546b949bf85b239f2121c9bf0aca1ad41ec82d9006a472c10e81c302c6194491b91c9013601541678633050e090c8e78b38937f449416c81c30c663ce46b9499da45a07023acc1691d411ad616c80350aca472c10e81c30eb240e4013823701aa3a8420586b5049e2c0c4df82870ecb2bf4121475985b207fc35ac2d903864734716465182c61d6216cc0350aca472c800821d224a01bc317840b07e24754559909502d2058c1438ea1097e0e5c8eb83dd00ee18c43288fc11c860b6469c81c11c82042c7ea46518aca0874317840b23aa449401a9001156605a41cb80770c6201bc8e583f1212a0a1c25f8ea102c6055432882d91a721ad469a8fc51ca51ad621e880f089919468df91cf0d6913568e78e3085b309bc8ea91d707ba0fc403787650a9a1bac4fe91db06820b6432c86571fed0e5e3308397140112fe02a84be861f1354303423187c6152c0e0421d861e159403b8651056e0c3c2b280770ca208745f48035200240d4892809b02aa058c4ce8a5104622afc8ba8af494a32bfc56a856922e22ba2328c24f17d200d48e59035224a018c32889bf806a026c0d582c2933b2bdc57c82308ca30a1c2cf8651006a472c1438af713391e960848103026e0caa328c6511dd6193432f857b0f49267657c8eea8acb1fb42b246518c8a194434887a48acb3e742b28d888f4b15f44f8457f875e0d021fec6eb07f90c3e81a81c3006a090403187a52002472c8e2830f050e18bc06a84870afe3bac330864d162a2cd42368a50861f1e941208063006a061c2d081c3224a011c04d863302c606ac0d681a50c5e391c6b98115131a26fc4d7853d061e26726b9cd71239e35ca3d2c1c30c5e1e921e5c3cb1a59472609f91f68aff1a4434a86450ca215fa8dace3b04c237728b1d1631c8d3b4629c8ed09e7b14ec75949fb8c9e3cf20ffc1ff13f5468614082c2a2f30c8c06e4acb959604a456f516f8cba15f2795cf2b0cba11b24fdc9fb1c59451e29991a0a2771a6c2a08496960301d40908b00a20311ac4a842358e5e07d2116c235045a0c1a78dc1571e36440288ccfc5014211040aa9119015941068208f5f23a541067af8cc89f9b3fac6c54fc1a3c6389a35ace3104ba37aa10ac6b5042a0c1a7d6c0d112f93d7e317855a9d6304cc03a4e7fa1fa13aa73ec1c31c8d38de3f68b768ab7156c701c1c32116391a6fdc26f05192f265e48bbb0a562f0a37bc6f7020534fe09986cb1f59342621e8d089a3f070c7164b8189621462580c1c31b21065e0cb8f888e271bac21986068cf7194c234455b8386332a146c6eb23a1098e0ad905a838702340e1807704c61fb46c2428985120a320e1c07700ce070c2ef824f16021c4c046903507ab102c81c8ab3212a02e414580dd22720b5c1ea91b50ab615dc323867b22de0d041c44b0385920b340fa4b0184c202343f68d7483871fb404681c321163622146c28d060d2b767f58dfe95af14ec7d847d982aa44ea3a6c28f1b2512561648b8080cf019c3f6849480cf019c3a687ed011a11443ca8415087e10ec6c38c971b1a3d6c0aa81771f8634523a6c08d05063d7c3f68565192d1c4e3f687130929019e03387d90e9926068428b908e9b02345b647138fda023484286291b25159614790851b2512560468d888387023464b409d8df20abc390872312bd023604684951f3a02740468495038640d481c80d51d42102a0e1c08d092a4494143803523960adc03b9001006a019c130871303fe2b5c56a8ddf0b963bac21e805b083a347c004849902c645e204ec4950aca09040e189810c661d34439809c8e9b15940468495224a09040e1874d1303093c13191c105851d6609b81b88387023414384950482471401a91cb224a40042b2863303861d3469f8fcd004e1df42dd80cb01aa37441838b2f166e260458c474d9bd640fc73041c384c237ac5808b030385125624a862b011a125414790950aca38fc2c2c7951c95129625d8430892b01dc24a8e49011a1e5471b8e3c892b02342b2824f04c2098c73e90951d6212542529017170a2e1c3ac8872894b38e4251c7951c8912560468e7d212a466c3b98565049e09841318eb10b96) (q (ReplayFast.packedGroup 6 0xb2c16483d904de0e1a13bc277153a03643268661200e41e40a0846f15aa0b2448d8ae684ef3ca43129085155509165538afb0cbe193417b82eb155a1684125824504ee15f44218ad9151215a411188ee90870914561884301b109de16682c9005209dc0fa484385ee0bac2d0824b0cbe193417a8f29157615f4543822511de188c2b48ae307ce2b6c1df88e8848b2a2c122908b0f2a2ba484a8aae848b036417b82f5052a091406c82cb1fd62c1472690731581091603b824f108609147f58af0955b2ab4561d08515fd2aee0a09104955b2bec3108af6859f01bc16682cf07e244c2457c139115d2aa62e98433210d2a9e84580d908a210ec557900115e5091e123805a952f015c02746e385960b2413686e29527249c48e835112c12a1609a900a853f0a7c16146e387b20e1a122c2cb05921bac0a2838e81b3091417b82f505d60be44ce80d90dc62a0e43b8afa903309d41c446e3950a2a0c40c8acd01b20a8403d8f0b1526042c0878a970dc609d455d4a93950a2a0c40c8a9301b12a562ce861e950b0bd417582f9048a2a12549c2a100f63c2c0858acb04ea1b8a541c0d9159a2b9c1de82a115060bd417583e50bfe2a9a541c0d910322b3415082f505d60f9457383bd11f9206612280d91032210e545825715cd206612282f705ea0bac17c899d01b20a8412790fd0dc509161228a91004a01b406c82a105ea0bac5498acd15d22a0c5578035103245dc1f2884315cd2a0e21c803305960b3c5414a9381b20a84027908b155d2a0e80c808b15262a524dfc02522ed210e1de87c6848b091454180d9150e2b5456691f315f6210c4df424581b22a0c15082f505d60f945668ae7077a0912371c2f505d60b2c1648387071e1b8c1f64a839e522a1c06c82a1009e2a0c5664aa785960b2448bc91712420d4449c4a958116055c55e424595aa0a8417b82eb048a2a1c10f88e88473197c32682cd059209a401482390aee07f2548c06d152108e6134802904712a4e0aa8109096a2bca548c025157d2a2e17a82eb05f22a1617b899c81b3036456690e1155d1ad613586b49507403c55749bf9f322bc211cc23916051ad611b86b481c33cc467940d9959a038406c8ae5150a26fc02b87ed154e3e6454149bf951612a417c82eb05ee0bd41658a9115f6019c0e18aab051e478408689be952312a403788a30fda48045554a8b8fda2aa2542ca85090a2ba2542c057150d228e219901c81c32b9406c80570596038454c8a931f322ab459840e180ae0bac17c80e1021a1934330846d150a033445840d995ca0bd417c84f1152206047b58ab301b205645648565158503665598a8b00ae0bac17c80d9019a228a545c057152a15945454a9195ca2bd43ab8a9095eb015c16582cf095e22bc084810b027a05542968075150603340ce4a9195ca015c548852d09e20bac17c80cd01b2153c4594abf859a0b3c1f88fa2955b04f44574a99896a45024d4c9bb06a226a254bc13f115d294613c8ff8940302847c848af895e46b2421c1470dd609e48d748359fc613b22aec55d0b35205e06d8413115d019e84280668ab31a047974067985a015c033424d849a15641f781f88ecb10d409e9055095e00240818107075e3eca3a6c31d245d1c6e0bb809a8acb159402b8b89090a36242b2d183088643742b243fd88660ff22b2c05716d9121e25a817702050f5647c912b114d0f2e20688ae84871b1c4ff4231886a01bc82a84af027a40aa075c6cf1f6102f641a81d3108502be05e848680af015c81c80af1f9e03ac0d28f6e80d746ac2b2405780ae01ac8928de880d700d4118806b04863f3c81c81a50129090e02b8231200235146ef423180ae08c41e580eb1af2090c0868d228487411c8248e0081d7090c07543cb8462015c1e5871b01d703ac01a8fcf0e0240d4134843507aa1c0481c8f6f0172416401a8025083e09a47e7912500de060407880231a820fbc81c903501d600d420584d9080e0c7432a91b70c9615da38dd2011ae90f568d583d502990f2e1218057087a473c226853f0c663602121c2411aae009401a805b1ede136418e82690b7607da02bc0eb224a02bc0128243200233e488981d700ae0f2c7178e531cb234d408c878287973b247698ed7173a35c202bc0af0486075c01291132002015c81f85cb04be38ac63f8d2880af0f2c01a8243239602bc012806f1f3a0a1c38d83f123aa015c5f484bf00b51c6e0128035056e46ea1e5c0af0486009401a91cb01d6090402d80d51f3a0a1c57d87648487090c8928e49048600d48928f9d0e9a0f2c8d58447821a34d21e5cd9305b31e4c72c4243815e009416c8243210a3dbc0aa8e451d06093c12f807f0106389c21a813b1c823f14696424381d6391c05780eb087a090c8239049089a205c6c842d9815e009401a824100b6032c16c84471b120f2c8239214888f172c2b680af004a10f481f844d0bc6093c04184351f3a0a0c68c871b0c6639546ca42d981d6391c01a80eb05b246ac12142d9815e009401a824100b6032c59080eb05b210d472b8d911c7646c490142d98102020c085826d01660b4c71642439a6604346c840afa24a02bc61b806b8462400407580af215230c45f6844700d6129c8fd8c34846302bc01a8a012356090a075c2d91eee058c0aa8f9d050e00d48e59001208602bc8928a5118c6) (ReplayFast.packedGroup 6 0x231c4988845822a31ba3ffc7ff108a039c4648725119d21164978725124d1ffe46c872511bd1e66466892d01ce23723b4c7690f32235c4a9479992622554464872511991da66b48c071ac51cd61a9831d04660cbc06e46d7884a10bc30345c7883e10a4303423386a60dec18e837d06f20bec37f820f0c5a18841f681ab0466255c85f828d05ca191c3878acd07a719148d1851484670c74119802701bd08ce1a98379063a0bec31683ed035618841bd86ff041e42fc172828d0c96191c33c870f01be01542e3859121ca145c566420f863a083c36b90be841f0d4c1bc837b041e0a341e9910b046601643a18e4f128e32d44a143d386a60dec1e988c68dff06dc3a383ec87a70d4c1be82c105f60c741e983ed0e8e24c21e9c35306fa06dc4984209884a107c1044353863a0f4c1a9912b0daf08bc06f43539eb20c74802835286670e7419943539fb6255418e835307a60bec1f281b1036e3f6c274894f0ffe0c741a983d305f60f9c38b83e5035627147ed84c10dae277451b839d01ce0d5c355879d0ed21e64171866513251b5e3ff84c1063a0d4c1e982fb07ce1c5c1f281ab036e0c0c4e28fdb0592199c36b89950b5226dc1ab8e13044208946fa8b9f1b62009c17188450c961a0c4c287350dfd26de7ed831d246228d24cac7170982199c8b5878b0ef224944c9c357136d1b5e4eb89ed073a039c1ab86ab0dae26da3ffc35307a60c7417d83e503623f6c46347fd8ffa1ffc0114991932226544e84991939e26442d18992939f169c2d489ce98cf233c468871911992fc615188b884530c54101822887a70f4c1a98fdb17e20fac0d888c697e30c741648ed305fe20dc06e4ad9836e39aa4e3c9c9138e16a44c743d3863a2b641e9905e8dff042c3a6912b0ea21914756821d010e078401184270a290f4e0858ed307523c6c77989c51fb60c741e982e31eb21d3432589310dfe0404082875100121084040865509ea38ac0968c668dff042c3a6912b043a00a40408fa70dfd24c674589548dff1bfc5f8893119c11bfe37f8d5897e334bc3228421022e38c47158bf10a562362470c1311c4d235e6b2869b1ad11916210851489eb191427a88e109e6235a78fce311c5614ac71344f589ea13dc4ae4ed3863a3b4a78dc31d074e3b4e76984949d5b0c747564f03863a2b62764c0452411352621a870095b306dc06e4957838a07e2430c6792322453210ecec910c204bc10e48619d922b62422c07100da3b246a4811518911d0e3a18784900f293c713464592c6255c27c88d88b373e7c2cd4353863a48c4322418d831a21144308353100d3bce34983ab0929191618e80df063a0b8c32282bf225645740e28495079e0372769c64505c53b2609681171ea53ab6171864b014d274e2d48a16932b274c2d289949d4304ac2b0c25f0d9e1582745c4c1129d39fe1d2832a9cfb00fc04a4a5b807e0a1c04d49c5863a0e9417186470655161e3678131138908261068208815f0fdc2c384770b3e02bc52d45db8bb610c26f8c5390252204a193c035012e017402f8abd01720c9a104c209004537a62dd8f2a9a2f10cc25486e11cfd2ef60378f029733046488c4b7fa08a1e2a524ca491be237a45bf4a49949239ec10f8bbc949308841118b98945728ac1a28a488caf197432b84ba8ac3486420d84c6894b00840e5865d0cae15842524c9b9a2e326a72cc43f1e35395e0b581710f2d39561d483e69c9b12846a0461d82b6187271dc0a1022a02b2578c45f08ba041a36bc7610f391b562d481d315e118fe36a863f0dad38be164831b060d16c62d88fe69c1f383c1a6836506c626b2707ce0f13420da45104e0f86aa0d4c4d34a1d86ca0d5450e4dd989e2203a44cc8991bb10d1e1a3835f06b228820ffc1ff1851380610f8de9844a3792526c72114992c362198b0c8177094c05d4dd1830e15926cac071231d31e629c8c7894e747548eb4393872629ca307c44b0c1d34662a38d188ac715c42b14af3864a2bca371c1410dc508e67948238964705c45914d75800a4152060c0c120652c9e1228b269ae73744883442b8856412a35cc6b9086135c630b8510809340b40244d57819e125a6a0c53109893466254909698ff059c09a84b520461d4260fc4f51c552fc60aa815d0a2a38aa2c9cf29152d158e0e385930ac509f612d827c97db11ac49e46b78d6e0d025f4c0570ab52ce6004801100bd002e009800b00bd2cd6129825b1c192cce55e829696630e9c1d981be949b1c6438f8a48945b0ad41908b94944f289c52683591459289e1af8365144d2c5e60f85670ad23082281c5031e3d2c5621b8a848c3b14a4894455d8c3a085c2ae4b0d8dc23ff23c1c1310f052c1613c831695fb04ec43a4af988663a2a57ac0350135157e109855f0b392bce3a185b90d412bc63938ef28eb70b143ad822895d316e477240bb84ba384a05cc0b90176025256ccc4902322fc2566c80f129d2b2e38c8938959302744b145638baa158a561c0bf01e23f22560c4a916192af678883b301292ab6013901f00c12aae27f8430954f009c0fc831b0f2e36c4051453b8a76383a544c4630182029a543c6770311246e211842107560e94361484381b20234122427780821012122cafb048a210c5738afb048a09dc06c891b00e9210e13b80d921fa210a48dc11b02662af44578af09087))) (q (q (ReplayFast.packedGroup 6 0x345453c8f892172349c6989065190d29e612d8d330c463dd469b4603822a04be0978d2e8be717cc301843094ef231403b4a3786320c840fd4a35883e003404145e382621b3c264841b0bc51e7624d86c7201903b605084a101d91d9e3598f8485f70bec176824a8a1710d404343f98a1643e20afc39d0f3a057c1fc8766844f080c153822693db0d041c549dd89524582261d03d098527566d78fa9000a0acc7884495896a040a11ac237092a002c11a8062918b096c6c88257118a3f324dac9d5137226f438f89b493ab27744ea872313912776390872b139923166c288c507fa146c22b8d88918b231403a49d78a8a345a4e8c4371fc1273e9109008938b2af40c04045808a165c20249b7804e08f4590499da19a0372024c0d10166073c0244995897a346c03a49938826439a4b3c069224d136e26d90d892af0c94350458d87561fea1d9c3b30b192186337835d05890c7e18f886092a712cc28848438cf23fb23e6c0f30671031e06390c48e87433402a420d841a079a37ac24116411b8e0a391048cbf106c28e84c28cb710fc21e8be48af3135c234456184be40fa28fc53102621582284c5250936131e09884c4859b2a945488b088597058c7b540e98b0603a212ac49b0a3e131a11cc0a1184d036632f874301b2142457d825515a903663a185090af2036411c8509049e0bdc17a82eb059a0be4164865b0b7a0b2c0fe465b8a12093c17b82f505d60b3417c82c903ea0b2e014899c847308e4284824f05ee0bac12582ca81b314241278027160608f457b874304722b9454180d88af3096c57d40d98b420bdc17a82eb05f215e432d8b270cbe267428482590472093c17b82eb15da2b5457380d9059644dc125465f84722b9232dc57915aa3ca454e45798e862bec11c850904aa2b92165c65f0c9a0b242bb81f684731d0c11c85090596210c576864d0cbe15e4593824f0cb6198406c86e31f521f3423786f512a6097c573495395b62b7c3678a78908708e456a8509164e098454e42cb95da18cc5938509049e036416580d90c6618a411c8509049e02344a988431f52097c56f8ae121062b8a4a9ca9b04be2a82165c3d90595210e06c86e309aa2c1a11ccaed05ee0bd417582f90472210c4ce494d80824672376c24516110b2e32d864d05960b241c48387028a1bb2497c54702de3e4a494c04121ce16cc20349258e42252a284caed0a122494122892f047224a43198cce9253036411c86e3048a172c4a6856d125125362f28244925f24944218a8a92532b8c53b8ada8a13142457f42298cce08a438c87550f2245aa492c50915da2494842908b156d249657682450bbe013a478c7271c61235e8468de48a131424557908b15d91f362b38af68a1314245768ae501b20a3c83290950f2a42e458845098a121d0e2ef8683848a2bb2284c2a1009d13a647988f10b4623ba22fc52b08ad0d4e48f8345125d08ce28487fa8313257c4b0871912c501568858f0300aa0d4c1bd836b06fa0c7482f81ab079a0f6c79d914f03e6062411980530e8508ce274868308da0fcc255845f09d61094813418988d60d4c02a81891e06417c1ed831d1e76078c0f987cd229e0f340d5837b06d60df4119874311ae231a3a1c2c900be2ce401c8db102023bcc3a148d780a623543e78953129e249407385bb0046122c46b894d08c61d4432a47cd88d61f3245ec8bd17e222ea480c3f3083e13ac23748db80ae1d841f646c38d863ed2462c1150242345215cc3a705720fb244ccc2f1c32094c6f0476987561c4235dcd1b1e9d19ee35d8f0080ab442c1a9837900aa42fc3428769063a0b243cc80dd079a19ec7754799804e1e6202ac31d01ba0d4c1bd837d036e08cc02a428d82322fba107c89904aa305202ac35307b2083c146876900aa30bc13988c480ab0d4c02a837911fd083e3b4820f06a6417c0db837b06fa08cc72848c59c3209546f0428d9e060a323b0c3a9074e2bd2146c35306f224041a9837b06fa08cc1464495846e1ffa146c18900aa1da4107835306f60df44a088c512920a340d584950bc2254224ac769041e04846e3428d86d60d0c14685e11ca10a364b3892911b61c9433386ab06661d844c941898cf20d4c18e89b70311015602a8f03092a1da470c831d051912561a9837b06fa08ca02ac31d01be0d4c82f83cd035606dc4e2837906f60dac1be805900aa26547f7895702023bcc3a18494932b0d4c1bc905f226e06dc3b4820f06f60df44808233166a26524e2c353063a26de1ed80dc932b31ac12a8c1a885f10bc8904985895e12ac0534931804a0c5a3b4cf030ed109f613e889891bf109421684ec8ed3442c1a9837b06fa13a485f8379004e1da43ccc22f12ad1da61a9837b06fa0dac1648ef320be06ac1e68eeb07b639bc3a1d2350e85083e164831d06a60df41b5837b06f2083c77987690f3203723ffc0270c2a017a3ccd1a5036e06ac1e68eeb07b604141e987428ed3083c779835306fa0de48d2837b06d640440db81ab079a0f6c08283d3092a1d0e348869709ea2b1c59b87ff0f311cd61818ee6841f0c74107828d86a60f6406e42339262231a107d10b041e0d4c1bc8233217e071401381f884670d4c1be837904661d0c1bd9105063a0bec37f836b051a1cd431185d307da181c0d58421020a1da2422c11910891da63b487990ffe) (ReplayFast.packedGroup 6 0x6521aac35b13590cce0a28a82863f15144ee42e98d2619ea163c43720f50b061af8a1c857f02dc75642278ce61cea107c7371541081623083f881531b1405441d585922a9a029c053097d065617891c282bf108c21540e78a8a2b02049c8af012502f63f280a98b0a16640548021001a005400f87e10e4a1cc2054c15f0152039c1918553017a0afc0c886ff07522ce205ec15f0152039c19182b90f960fc486480150042102c2d9821b081a30142d088db0aaa2a7406c85a5001a07e43f48693075606441f483070c5241048e4870f0c8e0b9405e40e78f96057c054800d002a0fc407385e117e1039e2d287e8817b0e5c05e882d1046075440f40b58406081442740a982be02d407381b50b7206dc7f980a91005039e05a85a5084e0fcc1f880e705fa0bd41d583a9074a10a41e6888d10ce206c28a8679091221744428351183d039e11380b5064a0f9c160820f06f22c1c1bf80b51202007c1b68427020e0b04010800d002a2d7407381950ff9039e2608ab7032a02a40d5881101ce217a160c427083e0514275420f816a089c51a85770b8e0b041bd886f041e20fc1f984688583169405a82270aee171c1608ff3071d0b0651a801f0cee21bc10788490cea170a113c3d9016a0c942d28427083e0084006801f0aee0afc16085c703f228d418f8227034e0b1c7a38109150e13940a842c7909221741b281fe844f109c20f84eb044e3d1c424880b06d207fa113c427003e041c11381ff043a1fca113c2270fe60d5c41c422786d20d543fb415f844e1f1a05ac2270f8e16143f087250b4a00840068015003e1cc42c287250d1e042c0c38427003e06bc0db81030f5e1fa43d380b50b861f0a05ac0b507560b1c3558357073a0ccc0af876309e20ba45b78a670c361f7410387ba8d1f2d740da87aa8cef0e9418c836b07cd170e1d58f508b4b16643f2884d0b0910a6214842705fe0e9436145998b3206542dc88788b33089c5cf886a844f161411386f90e3a1d6c44d42278772161433b889f0fd6225c42a888f044e16842d18599105d089e33b889f0b0a1fac1dc889706262154447887d07e60fc42d2861b0d1e20c43c087550816220c2e18789104e216c0e982268b4b19dc44f85850fd60ee444b831310aa223c43e83f307e20ec4431840d0816220c02385b30b861e2441788270b4a216a347c6090c36185c418882f040e1a3a42ac58507721fac43e83f115391fae33b875b910616e61f98c268b4b169410283450eb515de2bb83290b7222022bbc5fb0aed19de62486768153215405487ea9137226c3938721113d1ac634986b101b23ed233ad17b0e8915de1fa86750b7215da437c021001a21bc0fe4c49973e1f2a2dec5bd01c52e7e1f885c1081519de5cf858488d319dc2344c278cee11b2480c4270cee2402602c41f001a2c1c04182bf07d521661d382948a0f141c3a2459987ea0fc42cc41d1a37647720e7c5c10f9502f605e81cf03a221622bcc67d0af1226e44d871d112d2fde2e187ca97e3016c2064b9f8e4e1f822ccc6170b31224e1778f2491231a4c3588fb490c30c2c43048518bc20c8415c861e909b1c643f0483190a22132413c827106122061fa8021001a427c33a857c90df0ca40fa482f90de224a413c8270e4e20ba437c8910e4e21ba43ec86b10fa1c9c44045858b0a0fc471f42b586420ad25aec021001a005400f87309673109c8a28518966b3a0c6414b119d7645f47614b098d0a0b9a44ac69505fe0c0c3498894960f107c006808306fe020257fc6250ab52bee08a807495ef0fc420687ca95e71f2c1f8840a95cf045c0764ae588d61f3a2edc06f0966176a0f7c1e103de008a571c2f11efd26a64d489ad868a0d744d642619bca098412f8c4a95c301c425788a288cf11ac2334853826e059c3a8477b8652427a0b0c16123e9028e429812301451cee39d89568c8312c482844df89664142267c4cf09be404a301ce3104ae388a221cdc3026a31921ffc44307fd0a36301828d187d178619082c1032115be0e885e10cda16a48b6878f0f161dec3bc856f0c824552429cda5014604c4605485190a61c9c42840a3814604840928c4881473694602403780e200dc0514adf87520e9c7d342b5874e0ad41f6463f874a0f9a162c63f0e960b1215dc32105760f9a56dc1b11f5d0f9619082bb07c92b5633a8af2958f12a42754ab7822a2fda0afc0e702bd2abe812809a954313fc2c6475b8ce2074c3ad437986320de41f34a9d8b76102a3b5c76b23d909f62af859d07ea008a107c20f04fa30d24cbc351132d083e13e820e9537128491d4a818ad217ae1108f12825f159c2f54115825e04545408b5c9507152c8a94a81950204546964a819506048408a8d150c0604b4540495f92c2257c393893495032fa454091690c6242e47ba8d6e950704545418a9b009e21dc8458c90950704b408a81211a2a2a0c3014a9b822a349a541cd2922d242e47ba84511ade10f43118d6c950342e47ba8e2b13ae38c253cc27d00ed04be08a8d2d022a29e40974a4b94fe2a043938a4a94f301dc09681150242345453c8a830216349c694824f1536156c67990b9038600b48378d6a9537034486884330dd60f644fe8a8b06820eb41614a8b8cb2191c3608faa95070a848428a832116324a541cd4b009e42e48b48d6c94f301dc0688121022a)) (q (ReplayFast.packedGroup 6 0x2bd232bce4b1c8220c46c4457d8f2a377a25dd1970cae12ec325857c83a3074441c43a38b320e8c37848398f2a330a418c0cf024a14ea0e8c1d10f2a391a40dce27078248346cc41d18c4a074440d8810905b20b447a482f8492379473a8eb517663b1c10f86cb11e920b6472835111cd206e40d84370c261e541fb8f290522129620787871fe10a4603780351f3a3dbc012900b052203d40a6900102d21294413c02310471194053481b886e1e541fb82791fc2103c794824913ca1e1e3c38b8890231e5461647a784a2377a3c3ce011cea088c6f746418c26176c32041d1849e1e1c0e887950f4e189467b47a78f2a0fdc02b862501c6103c76287a71c0907463ca81d119ee3ca43ca8bda83a31e5402b8625164e2ca404b906303a11e1e3c387951022011c018879507ee103c0268047049237bc73a822311d50136700804c9023330c6168811152e2ed2408c24f086e3f845c44787902200c43ca878719ea3f7c669478780621e543c3881a903f3e646cc481b987a3f7c62f48118f2a093c5c48e4713a230b2329c7931789145e1748516842b0854557464f9f72193c7dc86132002194c85484ba901723b41548934900710cc8c047fd84ea1c4a3fbc70907751fd685c8b4a8fe72f5454f8fb88e8f002486d45d78bae1d1a3f5c5d5243d1fa631690b918ee473c63a427da10a2d3a109c21304f91cde39b8d028163028405847e58012404a3f0c35d12311f7612e8cbe8fb7115471147d7a17231023e9c89900ed1f3e85c8bde8f97429463643d585a60f523e3c4af1f6d1f0e545832a8f7f42e466345f5827a12bc21a83fd09d617d43fa90128f77040c00490548f6f013c68047b3826a3f3a3d7c79b08551eae7a381048f4f15a44a147438e86113a3c8cca9225a378a3c7c04f19791e2e3c98cd68f13051c80547879e52013a3c0c53908551de60a08a508103009421b9177029a02023b3c61523751d8e20788ea8eb72d948218d6a8eab2b9c8e08b988ea7108438581710a311d2e0278b548e8f12cc21847438a3600ba39dd00f17211cde02b8bc08e67150c2968c768da30434368468f9aea3dea1e5c0db01a60f2a1e0c68f1c460f047094211804a01b482b80351f3a0a5c4bd82ef042219d402d47239ede3e7482c91668dff0bbc10a46fd886a01b42c243e58ec20f9237cc5430a5a3b6a36ac4350dd6051c56346d3818e1462368ca9719091b0e136813b23091ae654b8cca8d672a5c65b46b1a10a394a355d1f101c6103c4a1469d85a602ca347c3bd13650ad615a83ed07523e9a0f7cf010861003600681ee806f003401b45db801a176a2f9c00d0be519ee0068766841b003410644db801a136a061c00d0185085600682148cf300343a140c7801a031a33ac00d1339184e0068bbc8b8f003480a45c3801a2aaa0eac00d03a916f60068aa880a7003402945b9801a409a2d2c00d23d5166e0068ff68b3300343594585801a421a2bcc00d14c915de0068efe8abf003477d44f7801a184a238c00d08e110c6006843083cf00340f34023801a008a279c50d0455139e25584ad20a24692260cc791b9112fe53b8d7689173fac6bd44698abe187a215c7951b0d10a685c8c9e884f1c143ec441f8a6e419a123c00d2092416401a80251ede025c0368f291552060417880b90c42091a1fcc00d1ede10dc5de80f520150fd6360833e87e71194828431784da0c5a1f8d037155d0fa62548fc6878b0efc15843b198063fac6cd43a38c9612ea1cec1c703f90e5e2b28d8687071184231901d0b350d9e340878686c71b3c54d435b809e335a18ac71d0e4225aa164c36706c6242215ec351069e233a10cc00d07622aa43a24213801a084c10c8022856f00341da8214845700343fd86b90e21080608a807a81d3010484a828301d2101a05ec35d0179074675b8dbf1f322ed20e7cadd183102f633788610e961b4205aca451c4d02a609d8a508043199c1898b7f0d39007e15283c514e100561d184f90df900363e781d1017a1f1c57280a9001a13843e7400d95ca02a4213841f0f56139c33e80150b0a1b9436c801f0f7e0d6c06c800c803f02a457286d90dbe1b941fa83f30592198c179919e802b1f5c05e87c701521c8c35887e8801b008400f800d002a1cc4054842707ea0fcc44886630fd2399405a8e2a817b02a439f80a901b21f3c33e88910fd202f40e787d683a302a41f98578839f02a41f985790f9d02f62c280a90e3e1f840e78226816b0af41cb40a9856e003400a8af700b6017c05485c1227e1f3a054c7e101520adc57b8021003e003400a873100b6451424587d281530adc006801515ee02f402f83f10e8e2a7420585a10c4e16cc054839d0f8e02f438b87e50cce45ac3c78753062a0adc006801515ee016c02382a90fb61f743db83e90daa42843d587bf039a0e0c89540a9856e1ecc3f28667017a1c5c57b804701520c548b5878f0ea608ac10081d101690fa61b087170cce1a743c88f430f161de439987e90d5229b409286d2857b13c427982bd0fa50e7615b87b2872f13dc3d741d1802a07421bcce17050a330a1b6cae71a790be6178830104950af61f983f1018a122215bcbf715e507465998298815307443f280a9083e003400a86330c620adc15e91dd1e22020c11b85bd0fb6156c58b41d1801a00541f887e5015218cc0e8419585f2) (ReplayFast.packedGroup 6 0x15c11080ed0036047404f8811039e07448748d2283a3073c78581d0839f03b4616409f813e07440768f0b039d0746076828d0035027e07685df009a091c08e8c191e12317c62d81252062027a08ec11d048e074400d411d81da006c02b82531af237bc60c8dff2152348c41f811c84a703b400d828d185a36248548252823b047403d42539c82094c03d811d1a590a3602b8e16848f013471980ed8036015c110801b048e0744076801b05220a34214848b207643a46924429a002301c214428d98362fac1469001173a3072148c05721520a44245903b0fa510a685c8e0a852342a460d828d8f362ffa123c04d01da37720e8cf09006a01bc7bb81d11e2103b600d805701da0886123829081db088478580ec82b3271404a40ed8442006c0ac80ed1e1200d40378f771e220744214847905190746451820503a10a3602b828c88f3128408e8d408853015c69342219f2a08821d8c4ef17dd088600d806f246640042de8c0718150746861909d080d067e6f8842a82b3006c02b804d0b5e01dc42d40ed8036015c40880ed02b237c43e9415990221e6c617410f9cd2347485240ed80362044854805707623c2c600401b82b2330c2f5815908522b84110801b1a5a0094582806d0b7a410c7138e4302ae14a40cf8e16803708842f5842915c210cc0ac8f0901da074408588070c4a1bac08784790b7a1d7c00d88df1e921f7c785849d98be1a6c632447995c218940bf8478821f348c0878c1888f32b8423c810f1e1634f223ccae117b62fd462e81570f5a228c29488d9099a23520e8c15903a110a60ac822108f210a40868d58885310a411081590152389c091815908f233c421490431ce2088421b85c70152389c759815b176d11e6214802502b203b423c849d0216294405a449d8bd6174c214806d086e43ac24c8db3044111e61108159085202a4713812b086e17ac2e9806d21d612646d9442982b2220a04fcdb3093a127c29a84cb019e1a7429a8ab11f76355c04f84790d361a648228774844305640768d8882b317ac78480ed0f8e01b48218025211621745708b050b7a10a4664878b044232cc6428cab0a5a0562110c2210f26440c715485d81da422c7ca885c82b305640cf485d980e32723e3c5eb01da1f1c570908b10de217431290e9217a321242ecc951e16189464c47c7a1161f1c42e8df1198921763e3908b0f362f723e3d08b01da325a3a7c3c1118517ae0268e33009a422c66045af90ba30aa054c025015116ae03b8c3a8afb1d3c22843f980ee311a076c3f9086e0094805810b0ef233e458a904300da174c2be8f0921d612642d58e270b5e37fc0768d228b5f213475a81d91ce116ae6a08583a11633122bec04d1c660fe467c804d1982188c74d8f751d450fe62f58867110a0fe431286230f8e377c3128ae11e1239142b485830afa334c11085ae8b073c2c2b491690076388c69e8e730d36112429384a702ba13ec23984070b0616aa3e3cf090f8d22162f5888390ce3c2431186250f8e073c43ccf0b1c2d1f1e60c8c5f187a2a0463243f98bd60fe461645eb90f2422c2f591690c4a188c44187c71e163dd465d47c7a172335a2f5c5eb2116219c43c8ae10f8d17ae84588671e122f845e985690c4a188c5eb85eb17cd220e61c845f17bd22067858e8090fb15342358acc84ab1b2c12a487990de422c3128feb19aa3c2c658486fa1162f52433c04d0c4a219c026862510c60134437908b195921be785886ba1163342433ce671bee3c2c6274863a1162f62430ce9b1d39217e0268e3290bb094c70a485b809a30aa3cfc151043a1ea23a7c43b087e339a1d0c74f0f3e0e8240fc5211fb11f7640f8d268f8f045465487dd00f5120621981390f8d0e7e1cf8481095613b20ecc22104a20b4c0ec485584ea4662427c5991e89207e5738e18902310cc2578612851b226461f828d00f51bbe2a784a588d6203c529404d8c4a01321fccfc1161d0196775806487ef05243d441d180ea30b2026c04d1e520744408404d809a0fdc3ca83f90c4212921fcc3f903a21e544088cc3048f33e412343f987f210cc2e384a28caf1a048b7846c87f3174c21981d1102201b42c287951c8600cc7f487951a5907461fc879519860744251c795088a390a0e8c4a303a201343ca91690b4b1cb471343f989460fe402684330f2a0fdc01a86131eee400404b84ab02d2122432b85a50efa188c7dc86ef165e1a443108477164a1a6c4ac4657909e07422beccf50d3633ea251c1d10fda29da1fcc79523062e221e2c1711f7d0db62908c6485230fe404080250ef210dc1488612809b1884026885483a31e5470b404d8c4a0132094c141200d0136026879503a22e5c73a81291e0a37bc7f5881f102200a48048779026a0db471341d18f2a01340948feb102210dc01281d11c4e2b9c69e8a850b8e36648be8e7283a31de40548d99140234f2094c5df1fd60742026c7951c82128c0268feb102101367948795009a389c31187950f4e15f411083c51c95013679481290f2a09e4311804d226e195a42ac7951c8101363ca8033009a2e22426cae71a5904a63ca8e450f2a330c42685df03a21e5441c85df03a2169409485df00ee0742427c795107121363ca8777171121262a68acc82531e545778e411f7201d409488c4907f094c6ef48399e16377a286c61b0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x17f442781f69103384c5b882251b5121e608181050cee1d1a1d8c55f0a9909567098e231cf639d412a8e80823b0ec408e486788d6104c49e407d8826011403e485f8f9a12ea42ec5df048a2a947f58b1c90b7389c71587571c51215e22b8e268ebf11ac0a88623047e1894001883f01f246947f781091e8e0f4c407852d0bd61d7c3e940f980e2174c300800d01f243aa41fc07101b2158c2e981f70d0e180425c90ea905f26f44dd8719137120a671388079eea38c229bc5370a56422c67e444380ee110a3e9c07718f91f364d489a1134e0d2c4d144e99e4e1ed47b185ea855713a42d485a712c9081e10382aa8f8f239c1c988e88f4f24b44b5834b126d0c5649d8315159624da3c5c1bb1caa07023c3c23f01b206e430186770966198a27cc96d11ba13e44ac445f9172232c46688cf11a216a422f477591822334467839311851d7e4f389d314291c4e50c8a170e4e281234cc03b0d311a7619c817102d612cc183866308f63b22114c98f139627244e689c70452267a34cc6171e1a101a301c47b0962101c30b85188b5f2cc431180030ac6174c2d78f17034e187c1e98d4309ea203c5498e2a8b5f06fc3e683b70b5d17ae3018c388b17215c05e8888896712cc2c542338c2e08cc20341d18c2e07422d7c34f09750b864a489470e32252a0a3ce31028e0b82296ca4b149a29f438e8a46847f1a5c11f44c18d0e12e225dc41f1c6110a68ea8894883f027449d435386a6389a1dcca2f14460d4452143b187620d3486a43b1922a0d6449042cf859e3ee21d1c3a3145628e21d1c3a306ba0d4451843a3943e0d2c512436d812e3f921abce2b1c6214ac56443539c5638c42958940869f245c1a9834b06ba24521a3c41300890b8645f82bd1181051e170814718dd0b86099811b1ad10b064d489a51346269c1c989a084f331947f58eba8493316c1b68c5c844700640fa41cb9c1e266c4cb8998829b31c440f8c68828f047c5fe40cd825a04c4637409f813e27e41608a29069a28ca05ac07518ee1d5c637409f87720d1c4fc407da32a406c201401b9da21302001c003009a38cc310809f016a01b421b901d095a174c6ca801b04f2051c375871300fa0d0403e82ed074a3cec1c8407d871e0e3418c8f3a8037000c00d8b890006027c05a85d31b2a01b42de807d1a5a330c7b68e4280fb027c0368437203a174c05a8d9507ea000c713801b0c4a1e1c124807d0c4605344f080cd06920d3c1ab89e313be0b844f4414d8f4e385a066c9890286206c1f589e280fb000c576809f00da10dc80e85d3016a36541fa80031c4e006c31287870492033404f80b50ba63654001801b0c4a1e1c1248413008201b4022910921ce26340e58a8900fa008a066c41323aa10dc03685d3221227ac4d8835713ed02d6310801b00062e240018625016a05346f78003013e188c7048dff157635e409280cd0a750536001814d013e000c05a8abb23d2027c0368437076240720a6ccc31e0a391205ac0031bbe000c312841f013e01b421b901d0446000c713801b0c4a1e1c12480b521e612ec47786230ad20e8c41740b580061894111801b0f0e09240a680b50c46206c1f5898a8447000c1118625083f006c3c38a6f1985088e04f806d086e407400181d7096a47a2001c621000503be8458ca8800703bc04f806d000616f46a240ef813e000c00d80ef00da16f420b40ef80361894124841f044603ba20fc01b0c4a092470e821f01dd088638c82d4821f1b0419540038442027c21b801b009a188c08785c7083e000c5d28bad1d5e2d82001c41f013e000c311804d0a5a3a8c22b8543085114b67cc842889971ba43314429957610aa001c41f0006013400d8b8680071884026841f08521894245908b19a233a42b4821f04a2000a245d08b19bd10a6026841f00362e1c214821f083e189400d862104921d8a214c04d013e107c312810f1c4a10dc30985c7093239a469d811f1a81043e026841f00362e1c026841f0c4a006c3108249021e087c3b1441f8036107c5c586231f0e2e4a20fc6250852006c31186210492107c07744798e520d2c718441f9c0229241118e23083e336222fc7191cb510a600d8621212a18644a643b180824254559861923c90d1618084831d9103b61db9088813f027c6ef809f01da217a0e7c4b92039047647c88fb068a23f2077c41311d503b604f8c2d01da006c04f8b8881db03b404f887881db027c88f81cf1e0a330a04fc621009a03b400d80ef16f6027c20786251bda092470088290c4616f46fe845f1bf103be0768c15013e2b8457d409181de000404840ed823a03b4310809f023a006c31290b905223c2c5cd425382aa3f0a08ec62121720ec4129811d18650ec6129809f00de16f46184253a172188404f862504a6006c14888811e0a3c2c66b42918b7a0a3620987c884a742e404f862500de16f47858e1a848f06040628992813f027c110cc071bc1027e00d8221013e2e2a0e7d11f2081027e0e78221013e3c1478580892082188473d409f813e073c11082471e163862123d11f198908867f581ce83a3143c20341cf985e1d5c04f81cf01da18940e890f31861074602081d1043e310460191ab0761074600d81d111d6188420941d18036188412441cf9d362f5208ecf0517a903b600d8b40813f027c0268e34813f3fac42d401b8036) (q (ReplayFast.packedGroup 6 0x3e407d81b11efa0f4c50340fb862a38c42f587a711fa24241c988fa81f3185c3859210819b000c02180270c4a188c0518883016e029c0a9803b00fa467c421805b036206940d9875e814f00ec03e82e30c96467c4218883004e03340ee802301f208740538a8911760bf420385eb07ce185c18a40f983ba00ec03e919f234a210c441823f03aa03e407a86770752041207cc6990f55033601d807d233e46943cc8843004e016c7f780cd043a1f1c44740cd8dee136408140b7800600ec03e80270ba618040f281e1001a407402d8679057e02dc07e80f90abe408406e40a39106010c00186230c4a174c05181f71e4203340a9815108d603fc2fe901d0abe03ec2a6880f10b6240c493834d123903fe001802703fa00740fb823b0076174c303868701fe04040d883e712363df473f85af00b9040618a81aa81ff036401d823f0ac61a647a38e1e819b000c01381fd003a07dc11d8883023a17f42cc81bb1fa203341f383710752040410e88c6819b03340a385c701fd051e2a6880f15910476001802703fa00743cc81f70ba6181c8d28003047604741f58f1707ce246c73f86f7043a319c0a341bf8e32234208ec00301ea3d1c08e88288147220c06c8043007608fc00186230ac618042ff901d0146054c0a8877d097211ac0c786868147188c02188830c0206ec80e85ff01b200ec11f80030ac6028c0f384651e4203d415d82fd08d6130405340f5862a03d20ddc03b0c2e11c420340a38bfe18040018043004e036401d823f0c46158c02d81fb003211ac787901d107e1a1c10e83f5037e0ba42a6825480fb009c11d831d00b5010e311807d0c4a220c2fe85991e8a40742ff80431e4e174c051815101f6157c08e885a8147189402182fb110601f42fe901d0c4617fc00185991e8a426c1198f211e4e033405180ff843a230c466872111a1028e311862500863c9c03e85ff110617f42cc8f45019a0bec80e8003213608cc378864b1e42174c2af80ff014606e41ef86551d91028e0518551136903fe07f811d1c4e15341ab40cd9c62033446188bf06b222ea0d3c9731c4d01f6312862300863c8479388830006174c03e8151034e03ec7a380f721d60c5430081ab063607ac104824a835738c42f588fd1dda24220d3c07d02a2054c312862300863c8417d8f2705f2220c001885d0ba610a40d391a503560424004801d03fa0d1c71741ab81e2059c42d834f063607740f5901b0045069e2e9860103ca157c1a7822b062a38c203ec6250c46010c7908f271106000c42e85df01ea0c547a3807d043a1d3c3ba40f59c62033407a88c3119e07941ae88be80fb3c8417d8f27000601f408287510842469411581e5062a0d3c71840f59c62033405ac8c3119e0d7c45d407d85f6000c2e98429016a46940838009003a07f418d807c816b0bec793860103ca40741a780fd09e638c410687390629010e31288830c46000c44080431e1e213c05a8d4f03562b6431c82fd07560e9402a81bf0e8e040205ac0030c46010c78786251102061c07a81510366069405a91a51fde04247a383d3062a17ac481844311c502d607a815100e2180480e80fb0ba6157c3128003049e010c31188810366061c15e87a7016a069c39587251271069e49389350696258207ac04300061894311888101ea46940fb8fef1086223c10e8103020e06b40b38f47083e033438940f58086000c31286231102061c2ef860101ea087478787a90eea0fd480e40f58c02000c31286231102174c2af90210c0201c480e85d30c4a000c21480430c46220442e816501fe03f427980f5063a406c00640f5800618943118881008606b478783b08087000c07a80430bfe41d2021c0f5000618943118881030e174c0dd8151034e3df40388ab3041e093c3008043203a157c42180fb057a2a4c41684430a6e01dc124444382a2388c3e982251792110a15ecf1f10ad083e8d281f71fde19dc08440438c4a000c31180f5037605440388f7d0ba6180480e855f01f612dc2c6820f01f2452c0218a06841f188c15e41bb81ea000c31286231102117c0dd85070f3e1f1c0fb8601203a083c77181be8f8f210c18c83e7075606fa283c879096a153222fc0030c4a188c44083a9035e0f9c18c832503ee438c7a68601203a03fc11983b1837e059c15ec2ab101e2a4a155ce311e3e062212ac8c9118222fc15e8f1e837f087422f40f580061894311850702a201c442780f5037e46940fb8fef0c2a04244218f47062a388c20984050c3217ac47e88e3054e23da0dfc0030c4a188c440850701ea06fc0a885d30c020ec205ac151021602d4221414d8f8e23d207ac0030c460544038884f0216189444085d3035203cc07a816721d618040fb88430e261e9c40583150c2e2214155825504ae0532442c8fd0e4e2422405c5eb120a238c2d487d28e27384c7188f1f10161c4a283c0030c46141c427888380e21e7a283c6250006188c44081c1037222144218883234a3fbc447821d020e141c446488f918622e446588cf119a22ec393856e91071894001862311021804441821d00e2059c0b2901d0ff6223618a80cd1c61221600186250c4622040e081b903ee220c10e81670a99220e30086230f524074280854c91030fac0518153118622e446587a90782220442788cf06ba22fc42188cd0e4e16a46e9484f8bfe) (ReplayFast.packedGroup 6 0x64435d822880fb000c4338027006e09d400d91e70f32188c01d823f0ac6174c312804308d606ac124802301fa3bac183807d02d63f5c00e81fd1eb20dec3c340fd8e1605c407d866308f62e0207dc5d30dba0cdc259407d804e09d48f38799007608fc2b185d31dd60c1c0b58fd7003a02940fe866303721b7410440438c4621f2011c2dd0dd21a1a00dc867007608fc0018027006e158c2ba85f90c46010c03e801b0aaa008c11b81ed047608bc07d83ed05ea0eac1d481e10a2903ee00182750c4600ec11f85d301b207ac0f085f703a20e2417181ce804709d42e98b0303c243ac00c806d03ea1aec081837b01f9006e03e800310ce15d401b8623068618242a8801b12ae0164011823704760fb41d283ab0bee0612011c0030c4601f42ba801b12ae219c01385d300460bf417683ab074e187c01d846b01ba018420081e280b3016407f81471e7a36ea011c003006e09d44338027160617e431185750036255c03e8551007608fc3128ae307da44e41918019203a008c828846108ba123a011c6591e3a281a00dc003006e09d42fc862300fa1544433803b004e03ec0f681df0652052c0d48023002e3cb439887ad0f8a1f7c0c9872b0036370a0d4c6dd066e0e220a5c6230aa2203c2fb800304ea188c19481df045e07b411b83890e8a0abc353806f10da072c42040fb8bee000c01b827510ce17e403e86230ac615d401380431dca06a431282fd0296203c2a8803b03e6083c07d8388841f000c01b82750bf2188c80e886703760bf47728027160601f401d823f0ac6174c1d683370c3e41441c1845d03c7154406e848e835317dc00185630aea009c021814b04ea188c40785510076189413281f303c603ec063846b0cea123a0a5c02704ea0bb416b82650dba0d041c38f29029501f6001856310ce15d401385f9008600dc13a8623009a177c12a86a104f201f41e681a9041e09141668b1d158a2cb42999076841f00ec11f85d3041607843cb90eb02d6005c7eb41a9879a0aea03ec0030c4a09d489b85630aea009c021803b047e177c164807d0d0617dc2e9803b047e0784875801703da09d41c88389036606a47eb8603041d0b8e19b905080fb09d431185d3160607848758017003207d4235902920a21b74259870906e61a9c711807d0fde1fc415487f88593000c13a91370ac615d40138043007608fc2e9810303da08bc06c85f703a207841c49051078a3cdc4a9847f13f5040e13a86230ba62c0c0f090eb003207d423585f703a2040c828807d09660dcc4004279800600dc2fc86230aea219c12a86a104f2153400180270076188c16481df101e0b8c0dd80170e610b8e00182750c46203c0ef85f7226e0d0c30481850ac615d401380430c460dbc1578889110e222c402871900f90b261e680030577009c01d823f04ea2c0c105805a84f3188c2a68003006e09d42fc862310ce203c2ba82550d4207342ef85f704f207b40ef83890e8a14b4157886d1112222c354858a855f4074360802284f317dc001803704ea17e43118867101e15d412a86a10c4a44dc0f981bb0a5a203c22b827883e72104436882b020607ca132c27503ea0e2400c83410d82407212acee5049308ec16b83d701ae0cb2119c47f014a119a107d051066e1e5a106c47f21e1082e06a8055221a3baa104c373096507ce1548e2283a311ec258851321d6144400781d083d7475432041e18962137a0e7d0eb02061ed43e281cb852a3d9c71141bf864221520d5c7851e4207da0cdc321014d06164b1892703120b520c1c19b0fc5054e15482a3121905360a688f2813b0abc04e8ac90e5625b20a3c52f0a4236e208ec94912821ca44994103800e00643bd86a281ff150c63c852b1b8903e63c28f8303ed03d64428906819b244c49a890304ca249a05bc11517f9029e17d82f904963ba4105861e80fb211455b8feb17f900de0018f29006d016600d8b111b8500de00185630c4a00dc2ba80a7004e00ec07f86230bf617e42fb804302a2087403e877d05c601641f383a50756072c6338e3080b3000c2ba803b00fa1df417180270ac617e402181510bee17ec31180d9047e174c05b80cd00b203e488d40cd8f1606e434e854c80fb000c2b18575004e17e402181510bee17ec31183eb00fa1cbc05b80592236185c07a40b78006009c0fa8019016d01f61f5803b004e016c0f6855500fa033207fc57b007616fc02d40fd88d62002011c03b047e009c55f802307e6407207dc5b91046407207cc617020102de31180b6819b38c435181bb097502de0dd8100808700ec11f8071157e010a053c003006e15d431285630ba6036431185fb0bf217dc214804302a208740538ad51e4e3d2c441901d07ea072c7098e31117a233c466861b037d029e01b85f70bf217ec31180030aea02dc42182e303c607cc39782f105da033444180a7038206e480e8501030903360378041104e184a05bc21d006e17dc2fc85fb0c4618942ef8883203a0fd404f8e131c62230c45d83c305521dd419488b8816b1ed40c187b105461ee2053c419016a233c46188f11199028e3e087bd06a21f8a03ec07d0592247c1b488f880fb22fc45d8365119d010e03881ce806f010c01d823f0006009c31186250bbe220c051884300fa467c171864b0d0a02dc053815302a2061c06681dd004600dc0ea80f701e2))) (q (q (ReplayFast.packedGroup 6 0x3405186e70dd626c400c85f70bfe3d2c0fe40a3801a18940518623017f00dc01d823f0006006c2b185d30c120fac1a182750ffa15d45748c8f1146006489c87e30fbe0fb40c883a50fce08843e040a38c46000c01b8027007608fc00d800d0c4a10cc2e980bf1146005c07d8f3f0efa3b8c1f382fd07560ea40518ad91efa016c41a80ff03ca046a07fc18d101238ac71884f90e321f8a051c03b0efa0f9c1d58ee31e7e13ac27282ab2326028a07dc027086609d43fe8145079a13b4275820b035e016c2ac80c90f2d02fe0068625006e00ec11f8003004e006c21985630ba612b42558c8f20a21ff43038ee3017e2b6426690c700b502fe001801b006e003401d823f095a12ac82880271dc618942e987fd0efa0f9c17e84830752163416784f5017e05ac76140bf831214f4721400d806e02fc001800d003203ec01385f70bfe07f40fc831b233d02fe311800d085a01b407d8003003610cc2e980ff017e181c08181e5028e38c43e287e306ba1ef20a3c0031ee61a9c7a3811b81460af2081c003003610cc01b80fb001a01b421680ff017e006401d802703f6016c4f98fdb09d904068a884e481ff189407f801a817f003407d85fb000615d434f80190c4a00dc01d801b15c202fc0f68101013e0f1c718410180da24ac08040bf8efa009c168400d81f600dc01d823f0006006c57084330ac6174c4d890eb095a12ac64790510c460b1c30383f5001a154c081824f057a154c1d181490f9a293c03b80b78e6630342938c12801b000c01b8027007608fc167801b0866174c2b189b121d6188c0dd8c8f01f618945708187086612b401d823f0956414430383f5049e0b1c2ef811b057a02dc342800d130a0afc54480bf028e06140bf8456828f051c28d848e828f14b42688147077e20bc7ba8115093a2f6c5fa8c5d02ba27620a3c457239a30f205bc68709a6133416083a3028e045c05b41478a7a04542938c5c823710cc256803b047e12ac828860707ea093c16387851e92046c71883b9030a05fc0a34185a39a31920bfc52502d7422c685411b9e921e1408d82bd077e0ee208dcf490f0a384c1dc811b028f0e8c26887cd06aa0d241b08a208237149c29e8e7281f7189401b803b047e000c00d8ae1086612f42b185d30c120d0c13a87fd0dd6188c2ba8ae9191e228c30980fb02fe1f143da87df0fc60c447ab86671c46424c7b3861b0fcd03ee574803b028a27f41c884ed0e8a07b479786a7080e388c30c80fb02362074152882082370aa4153883281f720ec41282a31095037651b83eb16460f9a01bc01b052200da021c5bd22d2151c59187d50b021f043e287e30c4611e201bc0d90c46000c00d8043006e18942e9807d01ba0bcc15c90c081bb174c31283eb0ffa15d413a86eb0ac6323c06e88a3057202d203ecae305f60c847748850806f036431186250086006c57084330006158c2e9807d006e03ec4d88f2d0f5a1f141e091651a2a05746c640fb8006006c570807d006e189402185630ba603ec16380ff191e0fd42a9841306a60d3c081c6850ba103fe57084331146184c79687c50f5a0f0468a8f691936046c1fb40fb80062b8401b84330ac615d464788a30c263cb43d687e30f8a0f0464d835d06be1ef40f887b480fb010c00d80030ac6174c3fe86eb0aea01f4348869323aa08fc18a802d15a62cdc80c8ab88087006c00185d300861ff4311862501fe03ec17582f507cd03ee00d80430c4603fc00186250ba61ff479380fb0c96104c0a383e705fa120c20190e30d0a24f207dc0430ba6006c00186250ffa188c07f8f2701f600dc2b18c8f1e963d3445140ff8006010c07d801b15c2174c3fe80370c46061c07f82f502d61b9c78c810282d703fc176801b0086188c0c780030c4a0bec17a80fb0ba61ff40c38ae10bbe05ac323833f0826052a0b5c00300362b8401b8563191e040c451892b22b61a9c3dc87b10f8a0a9c71140ff81b2000c02180fb00362b842e987fd006e10cc3128623030e158c0b581e505f23c8407f842d0956323c3fd89b109061a1c0538413099a439c28140ff95c216042ef80fe82d7000c02180fb00362b842e987fd0b0200dc31181870bbe040c3738413028e063c0a5c923126625241c98946828f192c17882db0906438c20141038006006c2b185df191e1a7c07fc8a30fbe1f043e283930bfe1f8a07dc0030036174c3fe80370866189431185630c0e06ac06c89b1000e006403681f905f64224274403785fe00da06ec56305d60c6464788a3000e088a021c0030aea006c2b1804305fe0bd403ecc8f051a228a021c0030aea006c2b180370086036464740438826006c3e488a2806f174c18191d52182189414a401b8006158c01b827510ce009c01d823f0036188c8f3807d0086155406e81bf01fe08dc1f683ab075203ec1e98603099503fe13a85d303ee3fbc7ac836b08d6469425990291ae5037600186230aaa009c13a91e7007608fc2b180dd0e1603ec07f866308f644ca07fc27505ba1ba41c483af07a5037600186230aaa037411d802704ea479c3cc803b047e158c183847f032a03fc37486dd0cc612c411940ffa34a35c206ec003004e09d48f3803b0ac621540fb82dd00b6037426c847f0a2e083207ec1bf0c460ae40df862304ea07342e981f71fde1e147ac836b06f60b1c8d281070c4a) (ReplayFast.packedGroup 6 0x1bc2de800d009a17e405ec641161601447c38b18803f00342088003001a01342e980c30c4a028c16389331286007c47f827501fe052c1df8e24803f006c001800d0f9216f44a489330c4a073402685d30bbe03d405e801f0c36061c48782a5035d03d63c28185128e186c393890f054a388a00fc94912660d7c48c80bd0616186c4878395003d030e001800d003601342e980a30c4a1d8c49989490f9202d430080ff0862047438e84ff129502d64a181f711fe1e1415489470b5239b2051c003001a006c0e6804d0bbe15c42ba85f9032a0ba43e484f6806f311c7f58e888037188c00d8003016a00dc40880a3006a09d4312800d009a06a47888abd0c36030c0ac8fb90efa1a441f38314818700d404a8abd00de009c17883050172030c0ed87a0806f000c05a82750c4a0134006801b1c7e040c1f58433014600dc0b080f508163b8c4a48725128d05860db840b1dc6018c08dcf1705c103d607a8785064a18fc54941038c4a02d40268003001a09d40a58037077e102c49940f98f0a102c7908f0f155902d600d8433001a000c02685d30c0e15c42ba80f9003610cc026800d01fe02d42e9860715aa0034205811a81eb1f540818188816b174c026800d003610cc001860701fe15d42b88ee5062a1a4c64783c709ed006e0018f2901461894001801b04ea03d40c983eb009a003400d81a90006028c07a819300b2154401a8f11016a05820c9c6010c9d058630d852c816b000c013800d0d2202d207ac003003609d41278625001a01340d48183006e16ac1df80fd0d9624e44b083eb036a03d446740fd8afa3a3a07ac57d034d00de2be8e268037000c0518027001a013400d8aeb0169006e00d85d30146011c312800d0006013401b87450c2e03d40b0855100b20fac42880fc82c31d1407a87690c8e19641d58693234a05fc0a68f170f2e0584237880d03260dec0e888c68397168c1034193871e06d44a740f583261e140bf80f500aa0e34085807518a6207c628414d804e1d9a01bc04d001a174c00187990dae009c0e7814d02a61e140ee8895006e1e1436b817f039601541e6837b03aa319c0e8c11518a204645f941cf809a0034001817f03560c520c9c09f1032122c71341838a6e3c7c6278e911a7e3a3a0a9c5d303fa3d84234414d8ba63fbc30a821310b2187a02ac1931c49006e2fd80030146009c006801b00aa1a4c05ac40b064d0156051801b0006003402685f90c9e3b9401bc55100b2062407d401b800615d40518625001a01340e786930e8a00dc00d858d075601542fc829501fe13dc05a81830bc207b40e88f1680ab009c18082ef045e443402a87a080370134001800d0aea1d1401b85df01fe052c30d80f5101a064c4af801b0aa220640c381ed02a605320e7c04d001a3b940e741d1836a0e3a0e7c0ff08160b820e5c90712121c644854193832638520ddc00d081506be61d8e692076365a0c9c2571855052e4358e6681f73a8c62c903b1b6d010e2318042814718940068003039a174c2ef8609014610cc20781930c0e03ec30b861b128625240d7866d03ca052a0d7c40f12861f2448c867104560bec0a540fb809a003420781a905c21e147718003001a103c07d41a99d3242e47544193800615d42b8800d0146103c21981cd009a174c2ef81930f9206543498c8f086106560c6878512ae02f20c9c5750ae210cc07cc613017f2bac64740a3801a104407c80bf014600340268617128a250c4a381478b4638e2051c0a301f2000c2e980bf058e0034312804d031a051c0c7c5d3031e0c8418c81f6831f2b7c05383ed06da1a544f88b12831b0b8407fce99211633ba04dc3ab0d26186c04d8aaf06421852051c0f90bbe03fc0514097812e186c788909b1eca1852051c00301f2174c05f82c7001a01340518147849e09d41708146814701340068625017e028c07c85d3031a03ec001418d830a25244a382e1126623fc2b78762830b0c6c053417f9d463fac62c416b9c4e42e471541479d4631643468e3081f3003420887850006174c05f82c7001a189402681470e8a03e4127827503160d3c1fc4147800602fc0068625039a177c3048147064a255c3328649035609d47938893172a16740a5c9430ec6243c10185571289051e001878501f707342ef80bd929224644a589330d521c7405e40f98f0a03e40fb864705f61c42051ca69147a028c38e8a6a818f252c0638a4d147d02fe026800d014602fc20785f901f6046e3e482e10207163427b40fb817e003420785df01f603fe3a2814b030e1bba07dc04d001a028c05f8314818f298c530871914bd02fe2fd80030aea1a8418489570f0a0034207804d0bbe02fc4a4893312321bbc1a183890cde061c3a28771129502fe4a489330fc2006a051ce991d461d5c75440378f0a255c01b83890035010e0638488806f1e144ab809e8037389c74487571c55003631085df0d06006c00685bd006e000c02186db0dce005c254803b047e10cc2b185d30cc640a426b81d08087177c3418623003600342de806f0006189402187e30ba602fc7b987c50fbe1c9c33383131c46028c40d83c12116329a051c4bd039a177c1a182750ffa0b143da87bd055207b43d840438036000c006803700762b843be8623164645a431283e7008500362ef8683006e00ec11f8003004e006c21985630ba6)) (q (ReplayFast.packedGroup 6 0x1b741be83cd073a029204dc5f7004e17fc2fe809c80c30134006862500a2177c376801b006e089c00185d3081e251c3e485f71286018447583211e4e0be417d80a70dd21b7477485fd0af2487c17440618b523a4c8458ce880a3177c026800d0dda006c01b86250bfe014402a817f02d6060c4818f7d01fa115c45d8133189d01462ef804d001a1bb400d8003006e18940288027003e17fc1be81fd08163a5437781b70949014611385df0dda103c4a385f7128601443b1832105f20bec7748147128901462d48e9310c233a201bc0031e5200dc2ef804d001a1bb400d80510dd616f43128055081617fc41e4051806e007c2ef804d001a1bb400d800300c2009c04d806f200200d405182931c72031c0bc879700a22a8c81d8ace818f17fc2fe884f03ee3fbc2e3838504261aec4c8409b801a102c2ef804d001a1bb400d8003003e00dc3128061004e17fc2fe809d108e174c4998947013603fa04ec5d303ee07e433f88950032071c2eb81ee80c3189401b801f0bbe013400686ed0036000c2e9840f013a01bc0518e390bfe17f42eb84310962018417c82fb017a030c331921f0b2a2194717909b1e21030e2ff86490dd21db402a8a0b141e168c50640bd85e60c0c12540b58cc6487c2ca88651c5e426c2c740a38f0a3d74423867310aa07dc37886050bb50276207893301fe17fc2fe80610136211c4a3409b8f921cac39089410b86252a01bc0031e52177c026800d0dda006c2ff804d001a00dc31285df0dda006c37580b4806f177c026800d0dda006c2ff80a30bbe013400686ed0036000c05e80370aa217f432740378146026c2ef804d001a1bb400d8e3f006e177c026800d0dda006c423809c817b177c026800d0dda006c3128e3f0136211c17d90890a9a103c40680bc81471894026800d014602d602a81a902d616ac1df88fc8147013400685df0dda006c04d884700060734051838506ea02d42a8805901f60274464861b0d76039406640b58bbe013400686ed0036028c1c2817f0a9a177c026800d0dda006c04d8847013a03b40de40a38a9a0034001804d0bbe1bb400d809b0c4a028c013801f03fa071c00c85df009a0034376801b0dba1ba42fe8625016902f652f8925147502d62ef804d001a1bb42e988950862198c22e8acc8147211c20782fb2112251c499894b0e4203fa04dc003001a177c02686ed003617fc00f8625029a018620788eb016a24ca01bd089076e008e1da8fa6803f177c026800d0dda17dc00dc6230376013400680030ba6030c03086250046006c00f860704ea0fac800803701fe046c00680030186008c00f80272376003c00990e30cf2018a030c023003e006c00185f90c4a018404bc03520020a4c1f581bf07d90186006840b0006003400d801f0046009c2fc86010c4a3b8c0268437086601841f580fb037e1ffc1f68191074a0ea40a9837b18ce1d4435d40618bf2008c001800d0036007c01386010f323b8c02687ff047603fc17086930e163bac8c34023803e006c0068003009a174c7718411012e1894011860704ea3c9c1f5810323361f2403085c30319008e04b801b0146008a04bc003001a104400f8ee30036013421b84330bf202f43128601013603ec04b82e0813718940b7809b031d02f62fc800d0822007c7718003039a01342ef8609128e250c0c686690c36185c48781cb1289028e03785bd001a000c02680bc80c325244a089470e4a03fa01bc89312ae062c1928649172a2a52011c00d081e028a00fc6230036000c2e9801f01860b1c011806f006a40042de82930aaa00dc79080610b8e181c2ed8613068209d40f2850d029e106442f40618006007c01b822f0476006c011806f0b7a40042aa80350526174c06182c7001a013477a80610c360fc201bc01b004601bc2de801f2002000c2e980c3058e003402680370c261434030c555081603ec07c80c6806f006c011806f0b7a007c8008555006a0a4c00180c3004e003402686011dea102c07c879903ee0184081831d07e1008e0dd85d30036000c06180230c0e09d4026800d058e03fc2e3801f01f2056401b402380060324026800d0ba6030c163801f003610cc30081ab02c2008c08e80fa814b029433140238c0206ac219822f0c4a174c16380550046052c17e870b0ea63e6c32e8315227a16744a189450b463aaa0a5c8951cae08bc11d8027052a0c1c05287f70296198a0b0ca111406283c39380fe804711ac011414b8842109490f81c70c2e1b4a064c1bb0036000c061801f009a003407c80c901fe05640a5411d8aaa04720acc87f10d21c9c43d414b8ba6181c13a85c7058e00de2de843107ea00da064c003003e030c30087fe81870034205801b001a000c02680a30bf22bac32040a5847608bc3cb8e571b623bac23e80a50191007e00684110036007c03785bd0006003402685d301860b1c312814b01f624cc0d783c302a310ac6d6414b809a0034001801b003e01bc2de85d301860b1c0a5815104ea18042e385db0c4a0bec13f803682a3006c0b7862505f6174c8d291df02a2061418d861b155d0546001909b20dd052e00d801f0186052c30085c7000609d42ed833f0ba60b1c03785bd001a013401bc151006e08744d589c1069626ba0a5c003001a01340fb86150f0a3c44081c86513e238e207ac16f2479030e001801b003e) (ReplayFast.packedGroup 6 0xc652409b9cc60a3c8604081a1ee455c84a4035806a0f94061805a80bb1b3c2b684c9083617a2019d0470101001e0768007006633e4063403381da000c04d9001000e036402e80cd01de03740998033023503be02e80ed013640040038d1d01de18b43ed40ef819a0174076800301364004003811b031e03b4001809b01de00ca066c05d0136400400387d70136033406e80071c26046402e40cd80ba033400380ed0c5a388c04d90011a3a1152066c0ed0006026c8008007028e03b4001805d0136001c7098035019a04660969001217234346f940ed952e026a063c025162a45dc0a5409b80ba001c8458cbc80bf10f466e405d9c2e001e0038cf90136031c800804f0006017c3f480c7009e000c076805c818f001c02f809b00ba33e4063810f8cb61142063ccf901b2422c3f9405f8136017a048c4a702ba024204dc0c7009e026c02e80dd200203ee001877308a1026e063804f0006017407d85730b4a09d43cc809a81f70174063804f000603b606e8035019b009c8dd822f0135031e02e80c7019a03b44db818281db0334076805d000e063c31b80ef00ee095c65f40f98876043a077c4330dc2152c06c827522d20cbc19989fd0e2a12b425591a50e921a4482840ed8006033443b86b8819b422c063ccc3018e017400380cd136e00ec06c818f0c6e1b84219872d1c4e09d4199823f09cd03360638e491dde38ca063c003029d017602e8007019a031c67c80cd10de30b2053c0a71871033601d80d92002013c84a81331566000c219904f031e01e42a586e1080e120c102845b09c9031e41c8f0b01dd029e8e78c3680bb01740038cf9019a017402fc0fd000d017641c87951e163772029c56d242500ce0c786e507b6432c0a2854b01b240040e089f501ae44fc85f8fff018e1d2200ad0b918e9001e019804f000640040038015238e1142019c0070b0600566038007831a009400380151c4e1de454b4015831a001c0eb9001009e10dc805810b01d9001e0c68025000e10dc58a8f2922ee020c71385ff002a18b42358e411c961b2c4aa401582c23902003ce41000e063400a8141226e391c363846b0e2e212408c885306ee255200ac0070e2e389c37986cb1f95001e0c6805304e6389c0038ebb1d961bcc2358ae70b0e04d46b14007831a014c1398e27000e26dc313805d1d6e2c7c58d8eb919e23a3c12c85cb050a01a401983ff0b1217942b591fd0bce183c85d90ef0d5a1164321801480bb001c0c689b704e6389c02e80fb1d7e15240a6815280bb001c0c689b704e6389c02e8549029a213202ec23d0c4e11ac1398e270d9e24f42dd80a7026a2a1402f842100b9029e19d80a680bf1cfc4aa405d92aa1cf480981c10e8e035c8cf40539c960634003802500a600ec2048b210b6a1012029ce47000e189c07c818a800f06340c786370322390423582731c4e001c0978159113a014c36780fb1d7d014e06c805d2016108401d823f004a01b444e911100be064c029883702ca06f439e895483273b243b78f9e80bf402c2109111004a016c1178797106e445202ec03b047e0094022840300ba017c0c98eea825f04d40974193804a01b4805807f0842079c383876e8323038c2358e4723e225420c7c63d000618ea0c6c68b1859062e6fb8caf1dde381a0c4c7951c6906167878ff31e423b9486b41838f2a33020bfcc071a0505b68428cdc82d71e54431416195ce348c0ec8d5c8233231c08c8d2c82b3389c097c15304b21b3c573812f1ab9054e5738d5e829b04d425a8167029a12520a7c8771c8d04de0b3813703790536060851282971f7470940ed9c8246cc7d28ae71ab5029e7608eb9014e03b20a3cc43188a31048018c3a826700d420491d502d904762538252823742e4742910f1cf1043e21f8d088207093c89a40ff8f2a423465640fd99f230b207dc49b04e603b471340f9a0ba3922076c51d098d03962308463020d03763ac8ab2819b1e5461540c9844a0ab2063c7150715028e0b283350145030e3b08ada8087036c459401d803a010a05ec5310d9e130a05ad08b198d02be2a983fc814f46cc2538d58814b3b3c5738d6c814704dc0824071821e1604038843080071884001409d8a6a355a04dc05722e500863938020812f1be48de40438012010a03ec69706cd00de17b803680c31d7410c40558ae21faa028c609015d01360138234806f0c0439a401f8a62204a00dc6811bd10036407854d1385000e3118002800f102c49e400380063ca42ef804d001a1bb400d80510dd600dc00180550b7a001c00c801f0c4a037202ac5df009a0034376801b00a21b6c01b87690352102c00685df009a1bb400d85ff0c4a1bac02a85df009a0034376801b044e174c41e8a0f1426136c38f8a0880a300dc2ef804d001a1bb400d800300a2189404d85f7012e000c2ef804d001a1bb400d805100de026c2fb80370c4a089c2e9840f1c7217fc2fe80610c26176c05e82f905f601f406184b10169026e00185df009a0034376801b006e0144312806f0bee026c2fe80610c9e0c8415a409b801a177c02686ed003601442fb8003006e189403785d30bfa184c2c6819b00c317fc0fb837d109d014601b85df009a0034376801b000601443128061004e17dc04d822f0bfe028c1be81530d2602742f040a38bfe28b478b83bb1e8a054a04ec0270dd2)))) (q (q (q (ReplayFast.packedGroup 6 0x186848807480bf00bc5c1404b816e24ba017c02f00963dd4711404b805e018402f804b029e42e405c405f813600bc030804f029e017c21a806d01b212a42a280e902da3e2c1f487050b0a3994062845b1ef217646da874902be0ea40be416d805e018402780d11f1205b2074c14f01a2413202fc05f029e189c074405f829e00bc030804f00be063403a844f02da065c8428da0829f00bc030809b029e064c0a1843500da03642548d19063e0e0407386df0db210c4835846c829f00bc030814f0327012c228414f80c200bc027809b029e3e2c44e815508a2105421f8bd71f8632220a7c04f031a01d4085814f02d906368428c4480c300bc030920a8303101c2d9840281d3034440b40b9a1ba3672030c0b9005e026c07480610006017c86e90ed19310186017809b017203a425480030dfa42146d0853f021a3eec9078d4708e6042c2fa8177020a1514030851881d312a40018143225a2c3402f87da8173000c01780b9210a31143f68da08173026c001802f22d2384c8428987188902de219806f0bae000c84a83b50e1e0a5c10b862d1299026e0178c071c31012e21f843b06b500be06c809b005e012c05b80e9017103ee21a84af027a41543f284ea81d3026c01789d5009502e61e5842a816f42c421a806f223e010484a8ab3157a08c414380b704e241e404280b90302031476f90e70b6218bc2ae830f086102e684a86fd0c5e03ea05bd11f016e42147ba8e60816f02dc8588231223e111c85884350e02010455e8ab3046202dc0c3818d03020bc416f80c5223e03a484a82871566010455e8181018a3b7c87385b10172064c06885b7116a229445481d31bcd02de21a87012162447c0ca80b72162447c21a8701216e473c7188e5f0ac237aa05bd12d016e364c8e78dd50ac236020cad0b10462010455e8ab3223e0634319819382b2091a0c6d0950dfa18cc07dc55d1299012e017809b01b2012c07d87ed031a03ec00183fb21b903ee0c680fb031a000c31781591b26000c0c6862f0c6205648e790b91b9d06360c987ed03261e54001818d2402315a015c00323aa00aa0c9c4a90866000c0c6842b102a24bc2a3919b02f23dc4272828b15f20a6a0c6c00323aa43cc015c62f005502de26a8daa80970364017804b031a02dc3f681e8816f1e4c03381c3030e31d422b862b016d06360c681930f2a42e47524193a172070c618418d831a06540c99206832b447c31990b91dae473c76c4193a23e05620c6c1c3008242147bd8c3680973e54017809b01b2012c08ecd9103863002025c4a902de151c8ef919b20de05e452d828b005a0c1c1ee907f0196012a017c02f21da1efa017c0d901360474876802f03173e5464b4133821a321a017c43520f242c40a18547010a0e0412786c5005e039c66685c51995039e21a8143070234642a384a900da399433d812d01cd00be21f802e823b0474099855b000603e42284133823a43b43e7411d813604742ad908b13ae000c8a1411da1da2f52089c0d10165037672880a58006394a04dc11d0f2a026c0528003223e3a7c06e87571d4903767b58795223e000c8328177085613bc6a9409b81ba047406c80a50266447c3d7911f0c52044c38082690846026a099d11f0311044e2ef86aa814b029408986b1221e1d5c3cd8dcc8227029406e811d0d62044c57e87af156605547cc91fe8227044c0c688748227421469a9085003e044c0998daa814b037408e81d703161ac405283d90eae42145cc8d6c814b037408e818b0d62075c3ab8e2b210a02920c5d0f302cb10345f64161882611ac52a411d81ba04740b0818b0c5205940c8cfcf031b042c00f416580061a240b2418b9d3605820c1d1f102cb038c209894282c343b4662414f887e1d0a08ec58301ba04740a780f92149053e887814f0f3632920a7cf871a261d541f185491926052609a9068823b3a6c2c140dd823a000c7a081c30ab6052406e814f000640ec3ab8dca829f04740018f410ab6052406e819f023a3d040a480030ab603741478f5b02ee26520a4c1c30006156c3ca911f1d3d04760a4814f01b205847f5811d02ca1fb46c541658f2a38d4879862f02b1047608e87ed1b8d04763ca8e9f21e643dc5598ecd023a359a0b0cc2f02c2443c0b24161829230bc3ca816118ae43cc1fd90a4829342140a48feb21da340a0b0d10f185d053e0a781c30f2a31448878c56829f053c0e1908518da05841fd90f302cb1e6c608416183861f2a0a7c1c30293196c84287ca825b10d403685850bb2050c68c85470702057c33d847b07d1044620981108057253420983ef0056439a080cb3b025a2d3a03ec525177500ae219804100de12a423d85d7086217542ae8ffb1dc23d6c37381770a0a053c0808577158601f40a4842f005609bc0fb4159882629cc13b90e705e20bbc7fa4153828a0f642a3906c829f12a423d85050b361b9c272414d80ce30da0a5c52518e5051e2928ecc81e30104559909521662af40b980f10dfd03b68bd80ec826704ac08f8d1480f301e4203405f887e017a097d19b051603b2096c0671699046e0bb8ab2823338dc5a640f5826204945b840ef870e0c740e0407186561afc03840ed82de02540088179096a2a643d28f470cb203d206ecf6b02c6419488f87952172428c6a840cd9926000c64840c799da000c67540c39946) (ReplayFast.packedGroup 6 0xec0298f810efa08fc67c80a7002a001c11b802701b233e4254870713b6017c1278c331d0630da02fc1c522ba1cbc8864053802a001c2a38cf900a6379463d903f239e01ac1278c7d1a72051402f406b9bca31ec130903e80c3005467c900102d5014e00a80070a8e168402983d91a72051409b81bd02e218d40a290cb0dca448c85f89ec80a700542a385a101c601f48008cf90cb60184035825f00a62cd2030c01519f2001c1f180871852097c74182d300c1021e2a3907080fb005467c80071846172c2b391cf1e0e309412783e313fe1b1435286c5182e289c1af82e70d0a2902035c4551c6101860588bfa80bf432c372860a80971a6c04e404583fe097c60a402b8aba10c2014c531028d0056845801500560a84014874a8057017c030802b21620114014805f00fa012c5aa911f0c52103c31586ee809700a44c0404580c2017c01590b100520184015879500fa01145ab8ba515fa1e042208b60808b4214014805f00c200ac3ca804500fa447c5a9879b16b101165d58b5b00822bf404a90b116d205547e2873680571e54014802a805f04f425787ba8053422c00a802f0542013c014818a805b3e540614029805e0054150804f0f7e00b40258015005e0a8402787950052011443b8bd88053151c25484f1211a01b421a81430b0a13ac2e486c50bce093c3c880290a1501160169085005e0054150804f009601ac59184f1030e021c209818f008a036438b8f8b07d21c148ca894b06120f84499839907361e8c7a183c904b2423c03b8be0810f005401782a1210a013c025802d00d6021c7ba862717cd021e0178877009501ae2a384a9211a32e443b8be500da10d40a18029010e10c4275824f0b920262016d085002a00bc150804f0f2a012c0bf8c0719ca00b47ba86271a0900b667f84131fbe159c112802d243616b2025c015005e0a84027804b2172341a025c015005e0a848428c070f6e013c3ca80c71a1e2ad459384a900d604b421a8333009501ae00a802f0542013c5f190851a1e01ac06680d11c7501ae150804f113a012e7ba8d10805700ac5c340158006260405b80a500961b8c0258015210a000c79490ed01a2338c0708cb880970054842809b000643b45f24015a10a02940178003009601ac00a8abb225e114421d8dcd21ea384200ac06b210a026c001801480d702940259085013645a40358d550da901ae001804100d63042025c04b139e012c84280a5005e02e406288070542000c06e809708ad03760eb8fa91f2e42cc19c82ef11260b7c2ff834e818b02e4842802f000643cc0628807043e094488182b1077e375a062cf951afd02e601782a1000618b4088404b813642140018c4d0006421404d80a5005e0a8490b90b91822012c63a40a5a10a301c052401f8262007a04dc09b016f1e5400190851c79026e001809b210a02da04dc02f00ee421404d8003018a231416c80031eea02e2062c02f210a026c150804b000642da05cc9d71cc102de8458ccc813742142ef8feb01b900ae03e805f005e00ac3fa809b033e031204dc09b00061e4c8428bc6813742e45ba402b80fa017c01780d9013600ac05b855b017102de01580b701d2037c0be81c3023102de07a80890202070c5bb9201179500ae01580b7017306ac59f40b78006275c8428b791e6a2f3a04dc02f00be01f404d812f016e02e406f879b029d037e020828f0e3502e609786bb003d026e00180b680fb018402f802f013602e4858807d04da050404284212226002413990b102520f648bd80f902da10e4093810f245a0f640e090ab078a037c18e80ef0d6e476a093c3d90b96473c22681270a36070485580df063a18cc8ed91f121fd01f65d3807d08a505b65d28b9916c10566001826f053d01f6298807c824f2f0c5cc8b6a8137018402f802f0136444c0048273216204a41ec812722f62604314818321722f12093c0f9210a043c3148182821f2da45cc8bc081f32d9c5cc8bbe81eb156c087409b81b200bc02f806101ea03e40018127013503e6093809b22d218c407c9085089e2f1c2958bce824f43cc88f81590c5e18cc88f8195011a09f207ac05f005e03d488f8003013503d60179085169e3fac5e0406181ea049c0b68061005e08c40cb418d85a6048c05941278f2a017c017819b0006064c0cd800302da018402f802f031a049c0a781a90357438459d41a995fe049e0748127051e010438d87f4833f070c329419b8f2a00bc5c38061005e2db40cd92011741066e017806103361fd40938b6c833705b4030802f0236065e5b690e116a905b6017805f00c205b40cb8d1521c22d420cbc10d16d905b63ca816d130106565e591cf1799064e5a281c31751063668f8b4282fb043459e40f5805e2e2c017806101ea007a0a7c003029d05b688f8b86829f156c59f412f9692070c5df40e980062cfc062c1c316ed02de5c58b6d0a7245fc5c8406180c200bc20b406180c200bc06c80b70bbe02e47d484350286039c12783810d8a17145c840b980be02dc017808d168102de0178b8f00062602030c02f170a00bc0308b8b017a2e3a04dc55b16810186030805f005e2e2c80381350216000c3188d4109422dac8418b6880c3017c017806101362d245a185091695026e5c590911a82126c5c640618136000c03090f3025d026e57d8b4080c301845a4865b2149)) (q (ReplayFast.packedGroup 6 0x74600a915e839f005454641cb802a389a0e4c01518c5071e00a8c60838b00546e041c1802a2d1a0dfc015181106f600a8c648377005459541b5802a3b120d9c015176906c600a8e04835f005472341ab802a3afa0d4c0151d95067e00a8dbe8337005473b4197802a39c20cac0151d6d064e00a8eb48323005475d418b802a3aca0c4c01518b9060e00a8ec282ff00546dd417d802a2ec20b8c0151d8105b600a8eb882d700546cc4167802a35720afc0151b85053e00a8aee829700546964149802a32320a3c0151abd050e00a8d60826f00546914133802a356a098c0151ab104be00a8d62825b00545b14127802a353208cc0151765045e00a8ebc822300546de410f802a3b1a080c0151c2d03fe00a8e3281fb005472140f9802a391207ac0151c9503c600a8cc281d3005472440e1802a3a5a06fc0151d21037600a8ba281ab005462740cd802a3a3a063c0151615031600a8bae818700545dc40c1802a2dca05ec015172d02e600a8a8e816f00545be40b5802a35e2058c0151bbd02b600a8dfe814b005461e40a1802a03f204bc0151711023600a8cf91711021e00a8e4080bf00546c4402d849e00540168e44808b17cc0fb4033a2d208dc1358f810362069402f8eeb05860ed484c402d9d06391a00dcc2d002b00540198057210a00b47ca8015000e006c001804480674214845801b00063332016d085005a021c019801b0006115c29c8e528067005402b800700de006c2ef824500062b442158c11004a10dc805803301e21c8a043d085005a3e5400a8057000e006c0018087182100b6842908b0036000c5f29085002a006c82180072116177c016408784224124391407d8d361bec4b6404594ee3682014cf0b1b05007e82080068037007c00a8a970036332a00fd0e1003e005400d82a1000e364200fc01b00fa005454b855b002a00a400f8a9700360114716808717c61c0429f8435012e3402043d0e1003d00a6043802900e629e2043c015152e156c014c01b005201f600f8015152e438466d4029803e006c0148e2d008b1e6c00a8a97003643845f180451a0100a600f81230036005406780b305a64384359401f802a2a5c052855b014a006c00a801f004e00a405883170d8609cc7e78d151b8e042c7264029802a029400f8a970036021c3808435011a006c71687b3002a1c0421a8fcf0216006c023807d0052028457384c709361d6a050c015152e006c6808d670f1a3b3203ec015013601f2043c01b181e007c0528087003648fa043c01b1c5a006c00a8a9717c610fc85c8c73089a14f464083e3010e2fe40508117015a032c2468f8121a600ec62a401f814a005454b801b003e02c40128317014e02366518e9b1b8d007e052801f011902c600d8c34814f009488940a5803600540038d9e803f006c00f8e2c812f114420a84c6811b005454b801b011a2f8c6808cf91945023621f801b1c5a02346e38c6b1c1a113400d851b005214f476a83e3029219ac6b3408d887e113400a801b011a006c7168d910a7a006c00a8cf9029632041f182d3010e02c45fc408d9afa33e4610401b9f2a006c0468015152e422c04b88771931025e00a8be90035023600a808d000d014e21a84af00a5006e00d809681331b0c68a4097a172005454b80b480cb152c0de404d84d2013200dc01b00ca3e546038015000e362a032c01b00ca025c0c88015013226dc04d80b70855026e38082691f9e08dc012806d22261ecc026809b1f02016c0d98ef4813708dc2dd86148133005403e8057014e362a04bc01500ca009404c86f50036029421580b70f02025c75086af002a009437a805709de026c3618e8719bd026e00a80250dea015c7438c8a812f00540758ddb0d86026c04b40b7802a015c053d0e11989029600a8065004a026437a82a1030e444c05280a71b464292053c51f002a009488980bd1bb501ae012816700d6030479140a5802a019401280990dea006c0c4409b9cb21e5469040998036038c8f8910080b7108477b80d900b603540d981b1034a0b0c322851315120ada03ec0150e0209a47e78237004a0364889804d081600ec11f8f811dee06cc0d881a500be276c16183b50c8901ae012911318fd019600d8c07002a015c8458bdc8037005400d806500d601f40278099126244bc127908b0f1e03fc784809b11ad0266027908b0f1e3e5404c409b80da10d49028584813301b421a85850b92005421592271e123c1c650407d80d6013c437406b80ca006c00a806b00da009421a90490b0a020c2e4824f00fa026421f809b1e1218ac78386511cb5026e3ca810d1a55026600a80570265025e368801480fb16142e4801508563c247838d8e80d7006c7ca801500ae422c5e84065803642147ca8d9280c310d43c44053827a13aa022c025062d006e00a80070a8e0364030803b047e006c5918053008a0f6469c814501aa035c77581bd1dba0a242cb8ec9043611ec28781c902be187a029c03b01b2009c11b877d1e66276a022c01b002a018478480070a8e33e4071862b162e01141408a150a7a30e200dc015000e018401d823f01b2151c67c801b081209043bf911b0b2201941e78171037a3e4c0a283b52341006e00a800700c200ec11f80d90a8e014c11b8ef10efa3e0403583d9028a21cc13381bd0c6a0ecc865801b0f3101ae00a800700c2) (ReplayFast.packedGroup 6 0x34ca03ec06d086a01f42c285c9004a043404480f8811f44bc0e540899e0e040c0a5407d80fa128c07f407d807603e4035c56701fa033c294815b0892124c0d0808f08e60a9c90e40298052040202dc00b0e75012e3f6806a805300a403f81dd1a9242c482481cb021a063409b40398a5215040c140298202021c0ee800b00b600e472e8535001613bc7d88029028500e60d7853509de00e403e80eb03961b0c025862b025d01f60b386c3006e072a01cc5a10a6a00e40e58ea1003d016e3f6805b00d7002c0e4405b8fda071c29a8fb10d8e18ac0de404d83263c24066402d819e0f52007c0e9001700b4044800f00d601fc039807d0015003e007860901120134142805b00fe01cc00584bd03aa44bc7168299077a0434091814680b70134044809900e6002c25e81d5225e07940e5400b809a0a14007800b0c12022423580cf00b502660268877003501ae0268285001e002c304808900d501fe00d812100ea006a03ecf2903a901ae06784bd08d6016e488805b1161018e092861c80b721c414e82fd1f1d01560ab81e2809b0404007c00f0fda00b2024c5410a6a0642013c0cd04c6062a00cc0d1009225e2007c00f01a23e24007c0190036009c016800f097a002c23580db019e3ca409289750a6a06cc0dc812d027603ac0e5400f89de003c0e580398d86052a007d043001d00de29a80ea805b002c02f402780360064010cd49010d007e09280cf0a6a3ec405986c70d9e0c3404e40198036007c2d0800b003212f42358027005a02dc06d80cf024a25d401081e716be04ec0e5402d8a6a168401680210ada47e412180eb03961b0c319812e805b410c29a81b1037204dc7d880298d861b3c0e540278016009c0604019803602240d381d5015a00a48218195021a158400c8130804304940678535098a3ec4059849f05a6027401081a2803f002c00f80b702320302014c08903aa031200fc01b2086007c01380290d86003c0e540298a6a47e40a54027a086002c05a819f16be06e404c81ca803f006c04481a703aa02b40868131031a006636181ca801f14d407581ae8017002c7f5800e801700640058efd02010066051800b809a002c794801a8017002c007804d030e02240148129200e04d4016400b801e12f4026800b030e022400c80290312070428e862f0c62076401b854d08d629d200cd043012d003e88b81870112069c0398029009a002c00c80070c6200dc02d800f032637642a6819108d63f4a007c05b000e061c04481a700e600a43048019009a09ac11b8631006e002c007803b1f02032c820801f004e06dc0d682c322b201f471d812f1fba42ba013c0070c62182401385270df61a6c53f91591435009e003803b1f02032c13582370c6238ec09783fd1fba120200fc007046e1ad413582830586053c1e7820a801f10cc00386b504d608dc013860923764104205824d001e00e430a806300aa15d42f6801f017e10c202dc04d000e061c04481a700e600a413582370c620064005818b0306045c34d8f8d01be00ec7c080cb1c76125c7ee81330a360ff4240404d809a06bc044818700e6069c00580690b960cc407e404d809a0a84003815901ad013608081870112002c2ad8189034e071c24d85cb12cd00b60e581d302263ca41698239026d002e88b8089030e002c016804584e6009403680070e021ecc026809b04d23f3c11b840b007608fc02d402d805a061c044800b004a001c88981cb208601cc0d3807f0dea01ac0e980ef008a06e409b407f9bca2d7c0da402d830e022400585a1004a001c88981cb208602240c38073034e03b4016807e81db04d407680ef95ce051a076c5a123e2178a01ac37f0069024608d80ec80bb0f5c07740518a6a3eea022c25f00b900de013818480671124048401d85de00da00bc0170039007e2d080508017006c00580198b42007a005c0290036002c25e8609000e11ac00c803b1f02032c820855b0c62451c07a4019800e08dc0139041081646ec2ad89ef007218c42cf818514ae169c52c400b81b2006c0148007001600ec11f855b010e09ac0138ef71f0208dc2548547086645a401982d107021d3400c80448017001c11b80270816156c7de800b04d60b448b480868373112c2e58da682b301dc12d81ae81af3bf45a040a3800e025a014c02900363fac0434029a22e00a4050c00700bd00a60148f5f014100a607c802903be3c1404b40298142028c06b80070052028206bc007097d028e06c80d7037207b440189f500be09bc40186eb027e12bc1ec91110146476c76e868502b20bbc17241b9816207ac05040d783d207b402f826f0dd610cc1ec814523b60e34545857f0372035c85f8f3b1bf507b62ad80a083d302c40f480a083d7433c0e541e98396097410041d5834e006c0ea81dc83cf043409641e5850a12420eac0250c12079414c81d503ce04040f481eb077a048e09e8187019e048c4b8890d23ee45e20f4c10103d207ae0e58b05035d07a61de834303aa182414c8187121a1dac46981570295079e0f2810120ba02c20f2c02520860c5c0e581af0ac202c20f1c15b02650636067818c8233104c0c380db0232033c2b4897d0cae25fa0f0d0b10ec9077e87680b683bb403c04b41a7810e028602f80a1222e03c200ac015034d076e00a91b283b3005424e41d5802a0de20e9c01511c1))) (q (q (ReplayFast.packedGroup 6 0x3e9a009c05121e6019c0078015102a004c03381791f42008a00ac067125e003a009c0d90026019c00784a90e0e0052009c54902de019c0078f930e063e5c2548069002648d403790f307c6054c049906d02f243ec7cd896f039624ac895865d15f21774140843109c6027a00ad19b02de39f40338296802700540098f2f00d10056009806921e625bc0b78549246a193487d401380d205bc2a4923500ce41bc00880050026010401f803d001e3e6c2548af90cc21c1c41b8015009e466c116907f063a0acc0fa40698a9205bc83e800f00cf000c832804e800f030c00c800702bd00960bd91d880471c3c0bd8022800f009400340618092148c02a404d809a00940be405b9e5202c402d805d0cd6052a023c04701b50176014805100b60d0c118405b80521b8c0e54035822205ac3bb8150804f010403c402580ae014200cc7ed012e00640e58025001e018400d402580ba025a00cc097004a02c401a802700a2015c00c4035804e42d400d402da3aa031a013c59300a1006600c801a804b009404b805d001d00960c3809700a2009c02b802d2092016c012843509c2020c01a8343039a009c5848051069e0ce48a48af4805b014402b80670686073413d8343039a00b2033c3430176094405240018002050c0018a97012e019c242812680cf0004001911f009d011621a9080804f0174013400180020522013c0670036011401381cb04ae074403d402780d23fac013406980a22a5c0348803029501a6874805100ae0282033c05100ae001c02e805f00ce4124823802722fa03f2033c0510296015c003805d00d2019c07e406980ae0842033c05100ae001c35e805e80bb01440018a96801f00040074045808a014202dc4352015014600080f0804f009c0b6404580ae040201dc06702e100a60008003001d009e0008609001d007e2e580e88033095c080400f81e20036043800f0052003402b8164801b015c006818701b6033c235801f0c660142006cab302aa015c00680db018203448ff811b08d6153c0bf851d1305003655981550082006402b81d720de11ac013800d00ae2acc0aa81d7004e05a406c8a73008241bc08581d3007609b4319854d030201742418659010100360ed90ad039600ec0a086330019009e7e281468033015c2358019081a011406d90df004d01160eb8abb008a072a00cc46b00ae00640c380cf01b60144316801e803310dc138808502163ca402b805b21ee0064060405b9566055402b805b1f8a04b202dcab3086e09c4042810b1e52015c00c81a50c5e0344028401981b6006405a4029801e00a402d8063829a071a02dd03b00b6003a014c02900ae036c03181bf019e11ac317805080c740ec02dc02900bd01561cb81c4809305fc0b88dd101bd00a60248029233641bc1458011012100a687b80288093015c04b8239029500a602b809701fa3a3407f400f801e021a00fc0490aaa260a007c00f009e00a402f801f00aa26fc00d405588d614d406d80cf13060144316855480a3104c4be4029a076017a00fc101003e017a007c087001e013a00ac06f0429003e0078feb1576006a007c04f001e3ca400d8f29039600a40cb8257002a01ea014ceb10395003e00780b10052001c04b80ff1df20402022cae7029500a6043801b03ae052c3e88ab2801f072c758808680030004007400ba3162bea000c003035e43b400580010542028a005c0010052002c022805100aa0364073808703962d7c0584055814e025a022c001008a025a029c6c90d9e0642005d0ed001500ee13980e323e20582019c0870f0603f2005c03b00a6002c034805502fa02e40e780c5025a112424d851d02ba10742e685cf09f613f432f879d06c611d416a86cd074200ca02ac001000e00a405381cb010e076c36784c9023e052a01dc0010076016c031805502f9018e314800680b7000401480530076102c04b80070f66038c315854d101e47c452e403b800200a40298097026a001c5428a91004a00ec2108423047e3bdc88882890c5615348c483070b2e3b241a2861f0e8a039202ac44501b9014e014808d0001014600380bc809b001c0be4029a1da000400d8029000e06cc000800710ee02f2014ce030035009e060846b01b63eb2000c05f004e000400584468003009c02d80010052009c054804d2086002c0b6819b003f007c0e5404da09200a2025c1d100e900a602580278006000200fc12b0a6a033c02a4001801e077403f802900a611ac00085a1003e0654031810d035601340a3401f88d616840868027009a04c40928db3003e106c8f7404d896a013471081cb0276231c0928086809b146c29a8ea70099009e313854f0092253a000c0530052009c06781950a6a04940318db310622ac424981ab082a12640d4800108e640bc045402788d601440134055877a068a028c0cf021a01540988535024a14ec0288db3033a04bc2398499205d015606784b500aa064c29a81250a7601440ce8427021d015625a80cf2276033c04380f50a6a049402887050fb20672013c54f00aa01ac20580270a6a294a035c03b00d501560c98063022d014e0d7807d1e1201fc012802900a601b421a85850b9212a407f8ea70a3638848f7808f0161014e03f86270aa6014c02a810d20b6049a029c13d226a014c19e867d0e822bc4236407d805201fc03e810d2092) (ReplayFast.packedGroup 5 0x34542b28000802f01443808423004600346a4801d004a005c02a40258c560164220402380a21a54349802d051e187a00ec051004a05e400e826901b208b418382d70c223dec27780548043007c7e7810b00120084011814720c2067a011c1cb006e017a00fcd49002609cc0e58033035d00560aa814b1f8a021a002c051000a3dec00481af003e1dcc07e80150295007e0288ab302aa072c00480fd0c1a052a006c051223e003200bc06123f1005600f91b8801b3524006401180b6006a004c009003600540254009802e09a402e801503960044004802f03c21bcc011402f80ba06ba00bc05103ae017400a8009008a005c0cf81a9032a01b456b401780a2005c08581d7002a002402281cb00a6021c07a905300bd008e02980e323e225a200bc05103ae017400a8009008a1bcc0e580111f9e21d407181af0aa2016402991f114f500560288015002e3dec09d826d2239005e0288017004606fc01780d500ae121404b402f80a2447c00a402380a2005c0eb801a802f014400a82cb00a2005c02b809700be121407f401780a2005414780410e36005c87e80510012154402b80db0046017a00bc015027e014414780410e3601cc00480570aa6036c00b8023801203d406785410045005600880090c6a01440178163001e005400480ae805f0144007813f234d0046314800f00a246a40088009002a154c03786290c5e018a016c02d00a10046314800e80130024315800e8013014403284af002200ec318803f00c610d409e9055005e00240ba8107099e1f0a01fc63100ca00ec8588062807b2acc028403b80a21a3c0328057012e005c01d803d090a035201ec05100ae00443478065002e025c069851b245100ee02880650d1e1fb400bc00302390046028806f00ca005402b8011027e036c0e5862b002e2acc079803d00a2015c06d805f00a2036400b801d23aa0f440288057012e034c45988ad115614a41a5803b116e1b840d5401780a2015c04b80550092034c29488b2802318ac02884af231a00440b9806f00ca036402b8097002e475400e83d1007e047406988a111660664456403f80a20194035401780a2019400a8057012e015402480d30a52010a008c051095e019400a8ab31e2a041400880171ef600fc024406580a2058c1f18f6b001a04e4032406fa16203ea016c02d0aca06ea036c6cb0d8e38b2035c05701b501a602b8e8d012d00f6028803d02e6025200cc01900bd00560288015001a05dc7b5401580a22a6443a80f70029018e0288b0100c500560288487027e05dc25a8109002a3d1c26e864480cf01bc028403f8e2a13d2011c12112ed00560388175075a)) (q (ReplayFast.packedGroup 4 0xa0c00840058002000c02380d10c5a00142a988b3007205fc293815e800b000402d801b0012000c02380d1086600742f888a70fda2312001c0030002016c00d801319e600c403a80ff0216045400b92390019000e02d801b0866003c370854b00150006003805b0036012c00c803d000a004c0018145001a0002003c0ff0032008c00180090026016c00d843308ee009c127825703961bac0a2839f12b624fc20585c10c5a2564003870d0e322572013c05b00ee006a012c0c90011008601080088047004c026400d88663f8c24185ef08c20032010c8c5037d0006000802700a1007e0008034803b019c2c240179252014200ac0510002013a008d09500a1003e000818e801b019c218400980020402002c16900a1000600680130002002400287ed1a290036006862f00a20034001800f002a10cc02b84130021005607c805101fa00340018057012e005474680e0802b014402b9017012d0046028806721ce09dc84a8ab3040a00aa006c001038600040049073028d001683980018002006c002800d0012017c0a584ef010d003605880090296014485881cb00ae025c055805e800b0144008801b000a002400680ff002a2aca002c051002642c40028f54801b0144009806901f90006008801b1a92021c028801f004200340048017024e) (ReplayFast.packedGroup 0 0x80290029000600a800100b6006c00280030fda0084088801f004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26595 : (runProg 6 (evenMask 217) (s26595,get4 s26595 0) p26595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s26595 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4154 u42 42),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5452,Z936,Z936⟩,⟨Z1799,(R (R Z6933 u21 21) u85 85),Z1799,Z1799⟩,⟨(R u120 Z2795 120),(R Z7541 u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4584 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1146 u85 85),Z5852,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2217 u108 108),Z7035,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),Z7678,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z665,(R (R (R Z4804 u8 8) u42 42) u72 72),Z665,Z665⟩,⟨(R u91 Z1390 91),(R (R Z6446 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z7160,Z2412,Z2412⟩,Z3236⟩,⟨⟨Z773,(R Z5021 u42 42),Z773,Z773⟩,⟨Z1542,Z6801,Z1542,Z1542⟩,⟨(R Z2593 u98 98),Z7410,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z5596,Z1002,Z1002⟩,⟨(R u101 Z1891 101),Z6956,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2886 120),(R (R Z7576 u21 21) u85 85),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4733 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1201,Z6058,Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z7078,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,Z7785,Z3100,Z3100⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4838 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1425 91),(R Z6610 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z7311,Z2438,Z2438⟩,Z3271⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z5115,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u27 Z1571 27),Z6837,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2647,Z7432,Z2647,Z2647⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,(R Z5719 u42 42),Z1034,Z1034⟩,⟨(R u37 Z1969 37),Z6977,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2923 57),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4756 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1245 120),Z6246,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2345,(R (R Z7098 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u121 Z3150 121),(R Z7810 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z711,(R (R (R Z4861 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨(R Z1499 u85 85),(R (R Z6718 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2454 44),Z7338,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3306⟩,⟨⟨(R Z829 u72 72),(R Z5155 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1622,Z6872,Z1622,Z1622⟩,⟨(R u120 Z2690 120),(R Z7466 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4506,Z191,Z191⟩,⟨Z1114,(R Z5772 u36 36),Z1114,Z1114⟩,⟨(R u121 Z2102 121),(R Z7013 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4783 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1355,Z6394,Z1355,Z1355⟩,⟨Z2374,Z7122,Z2374,Z2374⟩,Z3198⟩,⟨⟨Z751,(R (R Z4887 u8 8) u72 72),Z751,Z751⟩,⟨Z1516,Z6770,Z1516,Z1516⟩,⟨(R u121 Z2532 121),(R Z7375 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3589⟩,⟨⟨Z914,Z5315,Z914,Z914⟩,⟨Z1651,Z6897,Z1651,Z1651⟩,⟨Z2771,(R (R Z7495 u21 21) u85 85),Z2771,Z2771⟩,(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),(R Z5466 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,(R Z6938 u104 104),Z1854,Z1854⟩,⟨Z2806,(R Z7545 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z300,Z4666,Z300,Z300⟩,⟨Z1181,Z5982,Z1181,Z1181⟩,⟨Z2222,Z7056,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7699,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z670,(R (R Z4811 u8 8) u72 72),Z670,Z670⟩,⟨Z1394,(R Z6570 u104 104),Z1394,Z1394⟩,⟨Z2420,Z7165,Z2420,Z2420⟩,Z3251⟩,⟨⟨Z778,Z5073,Z778,Z778⟩,⟨Z1548,(R (R (R Z6810 u21 21) u85 85) u104 104),Z1548,Z1548⟩,⟨Z2606,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2606,Z2606⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1013,Z5606,Z1013,Z1013⟩,⟨(R u101 Z1899 101),(R (R Z6960 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2892 120),(R (R Z7582 u21 21) u85 85),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4738 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1212,Z6082,Z1212,Z1212⟩,⟨(R u101 Z2304 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z7790,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z686,(R (R Z4843 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1429 91),(R Z6620 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2442 44),(R (R Z7321 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3280⟩,⟨⟨Z807,Z5127,Z807,Z807⟩,⟨(R u91 Z1585 91),Z6853,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,Z7440,Z2662,Z2662⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4368,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1038,Z5736,Z1038,Z1038⟩,⟨(R u37 Z1973 37),Z6986,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R (R Z4761 u8 8) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6286,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R Z7103 u21 21) u85 85),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3173,(R Z7815 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,Z6725,Z1503,Z1503⟩,⟨Z2471,Z7347,Z2471,Z2471⟩,Z3313⟩,⟨⟨(R u65 Z872 65),Z5175,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1629,Z6877,Z1629,Z1629⟩,⟨Z2700,Z7478,Z2700,Z2700⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4514 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,(R Z5777 u36 36),Z1133,Z1133⟩,⟨(R (R Z2164 u98 98) u108 108),Z7023,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7654,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z622,(R (R Z4788 u8 8) u72 72),Z622,Z622⟩,⟨(R u27 Z1377 27),(R (R Z6414 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,Z7141,Z2378,Z2378⟩,Z3202⟩,⟨⟨Z755,(R (R Z4892 u8 8) u72 72),Z755,Z755⟩,⟨Z1520,Z6777,Z1520,Z1520⟩,⟨(R u34 Z2557 34),Z7387,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3596⟩,⟨⟨Z922,Z5325,Z922,Z922⟩,⟨Z1655,Z6917,Z1655,Z1655⟩,⟨(R (R Z2778 u38 38) u182 182),(R (R Z7499 u21 21) u85 85),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4220 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R Z5471 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6944,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2833 120),Z7559,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z326 u135 135),Z4700,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1193,Z6006,Z1193,Z1193⟩,⟨(R u44 Z2242 44),Z7065,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7771 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z674,(R (R (R Z4817 u8 8) u42 42) u72 72),Z674,Z674⟩,⟨(R u27 Z1400 27),Z6582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),Z7171,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3260⟩,⟨⟨Z784,Z5082,Z784,Z784⟩,⟨Z1552,(R (R Z6816 u21 21) u85 85),Z1552,Z1552⟩,⟨Z2630,(R (R Z7420 u21 21) u85 85),Z2630,Z2630⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,Z5656,Z1021,Z1021⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6966 u21 21) u85 85),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u120 Z2900 120),(R (R Z7587 u21 21) u85 85),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R Z4742 u8 8) u42 42) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z6136,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z2313 101),Z7089,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7796,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4848 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1469 u21 21),Z6654,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2446 44),(R (R Z7327 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3297⟩,⟨⟨Z815,(R Z5139 u42 42),Z815,Z815⟩,⟨(R u91 Z1592 91),(R Z6858 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2676,Z7456,Z2676,Z2676⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4412,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1106,(R (R Z5753 u36 36) u42 42),Z1106,Z1106⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),Z7003,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2936 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4767 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1307,Z6344,Z1307,Z1307⟩,⟨Z2359,Z7109,Z2359,Z2359⟩,⟨Z3180,Z7836,Z3180,Z3180⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4870 u8 8) u42 42) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z6732,Z1507,Z1507⟩,⟨(R Z2485 u104 104),Z7365,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3510⟩,⟨⟨Z896,Z5180,Z896,Z896⟩,⟨Z1641,Z6886,Z1641,Z1641⟩,⟨(R u37 Z2714 37),Z7483,(R u37 Z2714 37),(R u37 Z2714 37)⟩,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4542,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,(R Z5790 u42 42),Z1137,Z1137⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7027,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R Z7661 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R (R Z4794 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1381 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z7146 u104 104),Z2382,Z2382⟩,Z3207⟩,⟨⟨Z760,Z4907,Z760,Z760⟩,⟨Z1530,Z6782,Z1530,Z1530⟩,⟨Z2574,Z7395,Z2574,Z2574⟩,Z3619⟩,⟨⟨Z927,(R Z5376 u36 36),Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6921,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2783 120),Z7506,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z5492,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),(R Z6951 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2839 120),(R (R Z7572 u21 21) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4726,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z6040,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2276,Z7070,Z2276,Z2276⟩,⟨(R u44 Z3066 44),(R Z7775 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1421 91),Z6600,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2434 u103 103),(R Z7299 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3265⟩,⟨⟨Z793,Z5090,Z793,Z793⟩,⟨(R u27 Z1560 27),Z6823,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R Z7426 u104 104),Z2641,Z2641⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,Z5691,Z1028,Z1028⟩,⟨(R u37 Z1959 37),(R (R Z6970 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7601 u21 21) u85 85),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4752 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1236 120),Z6168,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z2322 101),Z7093,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R Z7806 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z701,(R (R Z4857 u8 8) u72 72),Z701,Z701⟩,⟨(R Z1494 u85 85),Z6708,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2450,Z7332,Z2450,Z2450⟩,Z3302⟩,⟨⟨(R Z824 u72 72),Z5145,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,(R Z6862 u104 104),Z1606,Z1606⟩,⟨(R u120 Z2684 120),(R Z7462 u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4448,Z187,Z187⟩,⟨Z1110,(R (R Z5758 u36 36) u42 42),Z1110,Z1110⟩,⟨(R u57 Z2076 57),Z7008,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4777 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1346,Z6354,Z1346,Z1346⟩,⟨Z2368,Z7114,Z2368,Z2368⟩,⟨Z3187,Z7847,Z3187,Z3187⟩⟩,⟨⟨Z728,(R (R Z4880 u8 8) u72 72),Z728,Z728⟩,⟨Z1511,Z6742,Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R Z7371 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5265,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1646,Z6892,Z1646,Z1646⟩,⟨(R u101 Z2738 101),(R (R Z7489 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R (R Z4556 u36 36) u42 42),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨Z1141,(R Z5805 u42 42),Z1141,Z1141⟩,⟨Z2196,Z7031,Z2196,Z2196⟩,⟨(R u121 Z2976 121),Z7673,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z651,(R (R Z4800 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1385 91),(R (R Z6436 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z7150 u104 104),Z2401,Z2401⟩,Z3211⟩,⟨⟨Z768,(R Z4957 u42 42),Z768,Z768⟩,⟨Z1537,Z6791,Z1537,Z1537⟩,⟨Z2589,(R Z7403 u104 104),Z2589,Z2589⟩,Z3776⟩,⟨⟨Z932,Z5431,Z932,Z932⟩,⟨Z1782,Z6929,Z1782,Z1782⟩,⟨(R u120 Z2791 120),Z7534,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4156 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R Z5454 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1813 u103 103),Z6934,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2796,(R Z7542 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u72 72),(R Z4616 u42 42),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1148,Z5954,Z1148,Z1148⟩,⟨(R Z2219 u108 108),Z7036,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),Z7679,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,(R (R Z4806 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1391 91),(R (R Z6448 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z7161,Z2414,Z2414⟩,Z3240⟩,⟨⟨Z774,(R Z5022 u42 42),Z774,Z774⟩,⟨Z1543,(R (R Z6806 u21 21) u85 85),Z1543,Z1543⟩,⟨Z2594,(R (R Z7411 u21 21) u85 85),Z2594,Z2594⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4264,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z5599 u42 42),Z1005,Z1005⟩,⟨(R u101 Z1892 101),Z6957,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2887 120),(R (R Z7577 u21 21) u85 85),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4734 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,Z6068,Z1202,Z1202⟩,⟨(R u37 Z2287 37),Z7079,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3101 u108 108),Z7786,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z683 10),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1426 91),(R Z6612 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R Z7312 u104 104),Z2439,Z2439⟩,Z3274⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5116,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u27 Z1572 27),(R Z6848 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,Z7435,Z2649,Z2649⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4348,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R Z5723 u42 42),Z1035,Z1035⟩,⟨(R u37 Z1970 37),Z6978,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4757 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),Z6258,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z7099 u21 21) u85 85) u104 104),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3155,(R Z7811 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z712,(R (R (R Z4862 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨Z1500,Z6720,Z1500,Z1500⟩,⟨Z2455,Z7339,Z2455,Z2455⟩,(R u120 Z3308 120)⟩,⟨⟨(R u1 Z833 1),(R Z5158 u42 42),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1626,Z6873,Z1626,Z1626⟩,⟨(R u120 Z2692 120),(R Z7467 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4508,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,(R Z5773 u36 36),Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R Z7014 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7634,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4784 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),Z6398,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2375,Z7126,Z2375,Z2375⟩,Z3199⟩,⟨⟨Z752,(R (R Z4888 u8 8) u72 72),Z752,Z752⟩,⟨Z1517,(R Z6771 u104 104),Z1517,Z1517⟩,⟨Z2537,(R Z7376 u104 104),Z2537,Z2537⟩,Z3593⟩,⟨⟨Z918,Z5316,Z918,Z918⟩,⟨Z1652,Z6898,Z1652,Z1652⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R Z7496 u21 21) u85 85),(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R Z5467 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6940,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2827 u56 56) u183 183),Z7552,(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4670,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1182,Z5994,Z1182,Z1182⟩,⟨(R u44 Z2229 44),Z7059,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7700,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4812 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1395 27),(R Z6572 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,Z7166,Z2421,Z2421⟩,Z3257⟩,⟨⟨Z780,Z5077,Z780,Z780⟩,⟨Z1549,(R (R Z6812 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2616,(R (R Z7417 u21 21) u85 85),Z2616,Z2616⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4286,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1014,Z5636,Z1014,Z1014⟩,⟨(R u101 Z1901 101),(R (R Z6962 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2894 120),(R (R Z7583 u21 21) u85 85),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z4739 u8 8) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R (R Z1223 u56 56) u152 152),Z6094,(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,⟨(R u101 Z2307 101),Z7084,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z7793,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z687,(R (R Z4844 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1430 91),(R Z6624 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R (R Z7323 u21 21) u85 85),Z2443,Z2443⟩,Z3283⟩,⟨⟨Z809,(R Z5128 u36 36),Z809,Z809⟩,⟨(R u91 Z1586 91),Z6854,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2668 u36 36) u56 56) u180 180),Z7442,(R (R (R Z2668 u36 36) u56 56) u180 180),(R (R (R Z2668 u36 36) u56 56) u180 180)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4378,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1040,Z5737,Z1040,Z1040⟩,⟨(R u37 Z1974 37),Z6988,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,(R (R Z4762 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6294,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R Z7104 u21 21) u85 85),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3174,(R Z7816 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1504,Z6726,Z1504,Z1504⟩,⟨Z2477,Z7351,Z2477,Z2477⟩,Z3339⟩,⟨⟨(R Z878 u85 85),Z5176,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z6881,Z1631,Z1631⟩,⟨(R u37 Z2703 37),Z7480,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4516 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,(R Z5778 u36 36),Z1134,Z1134⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7024,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2950 57),Z7655,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z640 u141 141),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1378 91),(R (R Z6416 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,Z7142,Z2379,Z2379⟩,Z3204⟩,⟨⟨Z757,(R (R Z4901 u8 8) u72 72),Z757,Z757⟩,⟨Z1527,Z6778,Z1527,Z1527⟩,⟨(R u34 Z2558 34),Z7389,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3614⟩,⟨⟨Z923,(R Z5353 u36 36),Z923,Z923⟩,⟨Z1656,Z6918,Z1656,Z1656⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R Z7500 u21 21) u85 85),(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,(R Z4088 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z5472 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6945,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2834 120),(R (R Z7567 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4704,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1194,Z6010,Z1194,Z1194⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7066,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7772 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4819 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1401 27),Z6588,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),Z7172,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3262⟩,⟨⟨Z787,Z5083,Z787,Z787⟩,⟨(R u27 Z1554 27),(R (R Z6817 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2632,(R (R Z7421 u21 21) u85 85),Z2632,Z2632⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,Z5661,Z1025,Z1025⟩,⟨(R u101 Z1939 101),(R (R Z6967 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2903 120),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4744 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u120 Z1231 120),(R Z6140 u104 104),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2316 101),Z7090,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),(R Z7803 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,(R (R (R Z4849 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨Z1470,Z6664,Z1470,Z1470⟩,⟨(R u44 Z2447 44),(R (R Z7329 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u120 Z3298 120)⟩,⟨⟨Z816,Z5140,Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z6859 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2679 120),Z7458,(R u120 Z2679 120),(R u120 Z2679 120)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4416,Z176,Z176⟩,⟨Z1107,(R (R Z5754 u36 36) u42 42),Z1107,Z1107⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),Z7004,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2937 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4770 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u10 Z1324 10),Z6348,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2362,(R Z7110 u104 104),Z2362,Z2362⟩,⟨Z3181,Z7840,Z3181,Z3181⟩⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4873 u8 8) u42 42) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z6733,Z1508,Z1508⟩,⟨(R (R Z2486 u104 104) u108 108),Z7367,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3512⟩,⟨⟨Z898,Z5184,Z898,Z898⟩,⟨Z1642,Z6887,Z1642,Z1642⟩,⟨(R u101 Z2729 101),Z7485,(R u101 Z2729 101),(R u101 Z2729 101)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4546,Z247,Z247⟩,⟨Z1138,(R Z5793 u42 42),Z1138,Z1138⟩,⟨Z2170,Z7028,Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z7662 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,(R (R Z4796 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1382 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z7147 u104 104),Z2388,Z2388⟩,Z3208⟩,⟨⟨Z761,Z4910,Z761,Z761⟩,⟨Z1532,(R Z6785 u104 104),Z1532,Z1532⟩,⟨Z2580,Z7396,Z2580,Z2580⟩,Z3620⟩,⟨⟨Z929,(R Z5377 u36 36),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6923,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,Z7507,Z2784,Z2784⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5569,Z985,Z985⟩,⟨(R u37 Z1885 37),Z6953,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2841 120),(R (R Z7573 u21 21) u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4728,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1198 u85 85),Z6046,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2278 37),Z7071,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u44 Z3069 44),Z7782,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z679,(R (R (R Z4829 u8 8) u42 42) u72 72),Z679,Z679⟩,⟨(R u91 Z1422 91),(R Z6605 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z7301,Z2435,Z2435⟩,Z3267⟩,⟨⟨Z796,Z5100,Z796,Z796⟩,⟨(R u27 Z1564 27),Z6824,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2642,Z7428,Z2642,Z2642⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R Z5710 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1960 37),Z6973,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7602 u21 21) u85 85),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4753 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z6238,Z1238,Z1238⟩,⟨Z2325,Z7094,Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R Z7807 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z705,(R (R Z4858 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1495 u85 85),Z6713,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2451,Z7334,Z2451,Z2451⟩,Z3303⟩,⟨⟨(R Z825 u72 72),Z5146,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1608,Z6869,Z1608,Z1608⟩,⟨(R u120 Z2685 120),(R Z7463 u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4464,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R Z5763 u36 36),Z1111,Z1111⟩,⟨(R u121 Z2093 121),(R Z7010 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),(R (R Z7629 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4778 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1348,Z6358,Z1348,Z1348⟩,⟨Z2369,Z7115,Z2369,Z2369⟩,⟨Z3192,Z7848,Z3192,Z3192⟩⟩,⟨⟨Z733,(R (R Z4881 u8 8) u72 72),Z733,Z733⟩,⟨Z1512,Z6746,Z1512,Z1512⟩,⟨(R u121 Z2523 121),(R Z7372 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3568⟩,⟨⟨Z910,(R (R Z5268 u36 36) u42 42),Z910,Z910⟩,⟨Z1648,(R Z6893 u104 104),Z1648,Z1648⟩,⟨(R u101 Z2740 101),(R (R Z7490 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z4578 u36 36),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R Z1142 u85 85),Z5841,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2207,Z7032,Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7674,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z654,(R (R Z4801 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1387 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2404 u175 175),(R Z7151 u104 104),(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3219⟩,⟨⟨Z770,Z5005,Z770,Z770⟩,⟨Z1538,Z6797,Z1538,Z1538⟩,⟨(R Z2590 u98 98),Z7405,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3780⟩,⟨⟨Z933,Z5432,Z933,Z933⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6930,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R u120 Z2792 120),Z7535,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z5457,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1814 u103 103),Z6935,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2799,(R Z7543 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R Z297 u72 72),Z4648,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R Z2220 u108 108),Z7054,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7680,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z668,(R (R Z4807 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1392 91),Z6470,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z7162,Z2415,Z2415⟩,Z3245⟩,⟨⟨Z776,(R Z5023 u42 42),Z776,Z776⟩,⟨Z1545,(R (R Z6807 u21 21) u85 85),Z1545,Z1545⟩,⟨Z2595,(R (R Z7412 u21 21) u85 85),Z2595,Z2595⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4270,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z5601,Z1008,Z1008⟩,⟨(R u101 Z1893 101),Z6958,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2889 120),(R (R Z7579 u21 21) u85 85),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4735 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,(R Z6070 u104 104),Z1203,Z1203⟩,⟨(R u37 Z2290 37),Z7080,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3102 u108 108),Z7788,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z684 10),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1427 91),(R Z6616 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2440 44),Z7314,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3276⟩,⟨⟨Z804,Z5124,Z804,Z804⟩,⟨(R u91 Z1580 91),Z6850,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,Z7438,Z2651,Z2651⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4362,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z5730,Z1036,Z1036⟩,⟨(R u37 Z1971 37),Z6980,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6262 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R Z7101 u21 21) u85 85),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3158,(R Z7812 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z713,(R (R (R Z4863 u8 8) u36 36) u72 72),Z713,Z713⟩,⟨Z1501,Z6722,Z1501,Z1501⟩,⟨Z2464,Z7340,Z2464,Z2464⟩,Z3309⟩,⟨⟨(R u65 Z859 65),(R Z5163 u42 42),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,Z6875,Z1627,Z1627⟩,⟨Z2693,Z7474,Z2693,Z2693⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4510,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1117 u21 21),(R Z5774 u36 36),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u121 Z2109 121),(R Z7015 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,Z7637,Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R Z4786 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1357 u74 74),(R (R Z6402 u21 21) u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2376,Z7139,Z2376,Z2376⟩,Z3200⟩,⟨⟨Z753,(R (R Z4889 u8 8) u72 72),Z753,Z753⟩,⟨Z1518,Z6774,Z1518,Z1518⟩,⟨Z2541,Z7384,Z2541,Z2541⟩,Z3594⟩,⟨⟨Z920,(R Z5317 u36 36),Z920,Z920⟩,⟨Z1653,Z6899,Z1653,Z1653⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R Z7497 u21 21) u85 85),(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),(R Z5468 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6941,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2829 u56 56) u183 183),Z7554,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4672,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1183,(R Z5997 u104 104),Z1183,Z1183⟩,⟨(R u44 Z2230 44),(R Z7060 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7703,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4815 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1398 27),Z6578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,Z7167,Z2424,Z2424⟩,Z3258⟩,⟨⟨Z781,(R Z5078 u36 36),Z781,Z781⟩,⟨Z1550,(R (R Z6813 u21 21) u85 85),Z1550,Z1550⟩,⟨Z2620,(R (R Z7418 u21 21) u85 85),Z2620,Z2620⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4292,Z88,Z88⟩,⟨Z1016,Z5641,Z1016,Z1016⟩,⟨(R u101 Z1902 101),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2896 120),(R (R Z7585 u21 21) u85 85),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4740 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z6096,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z2310 101),Z7086,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3117 57),Z7794,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4846 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1446,(R Z6626 u104 104),Z1446,Z1446⟩,⟨Z2444,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2444,Z2444⟩,(R u120 Z3292 120)⟩,⟨⟨Z810,Z5136,Z810,Z810⟩,⟨(R u91 Z1590 91),Z6855,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),(R Z7453 u104 104),(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4380,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1041,Z5741,Z1041,Z1041⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),Z6990,(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2934 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4765 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6298 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2356,(R (R Z7105 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3175,Z7834,Z3175,Z3175⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4868 u8 8) u42 42) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1505,Z6728,Z1505,Z1505⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7362 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3341⟩,⟨⟨Z883,Z5177,Z883,Z883⟩,⟨Z1635,Z6882,Z1635,Z1635⟩,⟨(R u37 Z2706 37),Z7481,(R u37 Z2706 37),(R u37 Z2706 37)⟩,(R (R (R Z4014 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4526,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,(R Z5780 u36 36),Z1135,Z1135⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7025,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z7656,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z643 u141 141),(R (R Z4792 u8 8) u72 72),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1379 91),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,Z7143,Z2380,Z2380⟩,Z3205⟩,⟨⟨Z758,(R (R Z4902 u8 8) u72 72),Z758,Z758⟩,⟨Z1528,(R (R Z6780 u21 21) u85 85),Z1528,Z1528⟩,⟨(R u34 Z2560 34),Z7390,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3615⟩,⟨⟨Z924,(R Z5354 u42 42),Z924,Z924⟩,⟨Z1657,(R (R Z6919 u21 21) u85 85),Z1657,Z1657⟩,⟨(R u120 Z2780 120),Z7503,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4242,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z5488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),(R (R Z6946 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2836 120),(R (R Z7569 u21 21) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4722,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z6022,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z7068,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7773 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4826 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1403 27),Z6590,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2432 u103 103),(R (R Z7294 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3263⟩,⟨⟨Z789,Z5085,Z789,Z789⟩,⟨(R u27 Z1558 27),Z6820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2633,(R (R Z7422 u21 21) u85 85),Z2633,Z2633⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4320,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R Z5674 u42 42),Z1026,Z1026⟩,⟨(R u101 Z1940 101),(R (R Z6968 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7599 u21 21) u85 85),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4745 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z6160,Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z7091,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R Z7804 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,(R (R Z4852 u8 8) u72 72),Z699,Z699⟩,⟨Z1476,Z6678,Z1476,Z1476⟩,⟨(R u44 Z2448 44),(R (R Z7330 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u120 Z3299 120)⟩,⟨⟨Z819,Z5141,Z819,Z819⟩,⟨(R u91 Z1597 91),(R Z6860 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2680 120),Z7459,(R u120 Z2680 120),(R u120 Z2680 120)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z4436 u42 42),Z182,Z182⟩,⟨Z1108,(R (R Z5755 u36 36) u42 42),Z1108,Z1108⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),Z7006,(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨(R u121 Z2938 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z596,(R (R (R Z4775 u8 8) u42 42) u72 72),Z596,Z596⟩,⟨Z1329,(R (R Z6350 u21 21) u85 85),Z1329,Z1329⟩,⟨Z2365,Z7112,Z2365,Z2365⟩,⟨Z3182,Z7841,Z3182,Z3182⟩⟩,⟨⟨Z724,(R (R (R Z4874 u8 8) u42 42) u72 72),Z724,Z724⟩,⟨Z1509,(R (R Z6735 u21 21) u85 85),Z1509,Z1509⟩,⟨(R (R Z2487 u104 104) u108 108),Z7368,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3515⟩,⟨⟨Z901,Z5191,Z901,Z901⟩,⟨Z1643,(R (R Z6888 u21 21) u85 85),Z1643,Z1643⟩,⟨(R u101 Z2732 101),Z7487,(R u101 Z2732 101),(R u101 Z2732 101)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4548,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1139,(R Z5799 u42 42),Z1139,Z1139⟩,⟨(R u44 Z2171 44),Z7029,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2974 121),(R Z7663 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,(R (R Z4797 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1383 91),(R (R Z6432 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z7148 u104 104),Z2389,Z2389⟩,Z3209⟩,⟨⟨Z764,(R Z4912 u42 42),Z764,Z764⟩,⟨Z1533,Z6788,Z1533,Z1533⟩,⟨Z2585,(R (R Z7398 u21 21) u85 85),Z2585,Z2585⟩,Z3718⟩,⟨⟨Z930,(R Z5379 u36 36),Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6924 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2788,Z7516,Z2788,Z2788⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5587,Z989,Z989⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6954,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2845,(R (R Z7574 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨Z406,Z4730,Z406,Z406⟩,⟨Z1199,(R (R Z6050 u21 21) u85 85),Z1199,Z1199⟩,⟨(R u37 Z2281 37),Z7076,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3074,Z7783,Z3074,Z3074⟩⟩,⟨⟨Z680,(R (R Z4831 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1423 91),(R Z6606 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2436 44),Z7304,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3268⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5105 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u27 Z1565 27),Z6827,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,Z7429,Z2644,Z2644⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4330 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R Z5711 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1961 37),(R Z6974 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7603 u21 21) u85 85),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4754 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 Z1240 120),(R (R Z6242 u21 21) u85 85),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2329,(R (R Z7095 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R Z7808 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z706,Z706⟩,⟨Z1496,Z6715,Z1496,Z1496⟩,⟨(R u44 Z2452 44),(R Z7335 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z827 u72 72),Z5147,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1620,Z6870,Z1620,Z1620⟩,⟨(R u120 Z2686 120),(R Z7464 u104 104),(R u120 Z2686 120),(R u120 Z2686 120)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4468,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,(R Z5768 u36 36),Z1112,Z1112⟩,⟨(R u121 Z2096 121),(R Z7011 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4781 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1351,Z6365,Z1351,Z1351⟩,⟨Z2370,Z7116,Z2370,Z2370⟩,Z3193⟩,⟨⟨Z739,(R (R Z4882 u8 8) u72 72),Z739,Z739⟩,⟨Z1513,(R (R Z6766 u21 21) u85 85),Z1513,Z1513⟩,⟨(R u121 Z2525 121),(R Z7373 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3570⟩,⟨⟨Z911,(R Z5282 u42 42),Z911,Z911⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,⟨(R Z2748 u85 85),(R (R Z7492 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z4580 u36 36),Z290,Z290⟩,⟨(R Z1143 u85 85),Z5850,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2209,Z7033,Z2209,Z2209⟩,⟨(R u121 Z2978 121),Z7675,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z657,(R (R Z4802 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1388 91),(R (R Z6440 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2406 u175 175),Z7158,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3233⟩,⟨⟨Z771,(R (R Z5012 u36 36) u42 42),Z771,Z771⟩,⟨Z1539,(R Z6798 u104 104),Z1539,Z1539⟩,⟨(R Z2591 u98 98),Z7408,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3786⟩,⟨⟨Z934,Z5441,Z934,Z934⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6931,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u120 Z2793 120),Z7538,(R u120 Z2793 120),(R u120 Z2793 120)⟩,(R Z4150 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4182,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z5462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1817 u103 103),Z6937,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2804,(R Z7544 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z298,Z4662,Z298,Z298⟩,⟨Z1180,(R (R Z5978 u21 21) u85 85),Z1180,Z1180⟩,⟨(R Z2221 u108 108),(R (R Z7055 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2998,Z7685,Z2998,Z2998⟩⟩,⟨⟨Z669,(R (R Z4810 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1393 91),Z6526,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z7164,Z2418,Z2418⟩,Z3247⟩,⟨⟨Z777,(R Z5026 u42 42),Z777,Z777⟩,⟨Z1547,(R (R Z6809 u21 21) u85 85),Z1547,Z1547⟩,⟨Z2600,(R (R Z7414 u21 21) u85 85),Z2600,Z2600⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1011,Z5602,Z1011,Z1011⟩,⟨(R u101 Z1898 101),(R (R Z6959 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2890 120),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4736 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1206,Z6078,Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z7081,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3103 u108 108),Z7789,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z685,(R (R Z4842 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1428 91),(R Z6618 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),(R (R Z7320 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3277⟩,⟨⟨Z806,Z5125,Z806,Z806⟩,⟨(R u91 Z1584 91),Z6851,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,Z7439,Z2656,Z2656⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4366,Z141,Z141⟩,⟨Z1037,Z5735,Z1037,Z1037⟩,⟨(R u37 Z1972 37),Z6983,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6276,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2353 u38 38) u174 174),(R (R Z7102 u21 21) u85 85),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3172,(R Z7814 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z717,(R (R (R Z4865 u8 8) u36 36) u72 72),Z717,Z717⟩,⟨Z1502,(R Z6723 u104 104),Z1502,Z1502⟩,⟨Z2465,Z7341,Z2465,Z2465⟩,(R u120 Z3310 120)⟩,⟨⟨(R u65 Z866 65),Z5172,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z6876,Z1628,Z1628⟩,⟨Z2697,Z7476,Z2697,Z2697⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4512,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,(R Z5776 u36 36),Z1132,Z1132⟩,⟨Z2112,Z7022,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R Z7652 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R (R Z4787 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1358 u74 74),(R (R Z6406 u21 21) u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2377,Z7140,Z2377,Z2377⟩,Z3201⟩,⟨⟨Z754,(R (R Z4891 u8 8) u72 72),Z754,Z754⟩,⟨Z1519,Z6776,Z1519,Z1519⟩,⟨(R u34 Z2553 34),Z7385,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3595⟩,⟨⟨Z921,Z5320,Z921,Z921⟩,⟨Z1654,Z6900,Z1654,Z1654⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R Z7498 u21 21) u85 85),(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4210,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),(R Z5470 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6943,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2830 u56 56) u183 183),Z7558,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4688,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1184,(R Z5999 u104 104),Z1184,Z1184⟩,⟨(R u44 Z2233 44),Z7062,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z673,(R (R (R Z4816 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u27 Z1399 27),Z6580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z7170,Z2427,Z2427⟩,Z3259⟩,⟨⟨Z783,Z5081,Z783,Z783⟩,⟨Z1551,(R (R Z6815 u21 21) u85 85),Z1551,Z1551⟩,⟨Z2626,(R (R Z7419 u21 21) u85 85),Z2626,Z2626⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4304,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R Z5654 u42 42),Z1018,Z1018⟩,⟨(R u101 Z1903 101),(R (R Z6965 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2898 120),(R (R Z7586 u21 21) u85 85),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R Z6118 u21 21) u85 85),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z2311 101),(R Z7087 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),Z7795,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4847 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1468 u21 21),(R Z6628 u104 104),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2445,(R (R Z7326 u21 21) u85 85),Z2445,Z2445⟩,Z3294⟩,⟨⟨Z813,(R Z5138 u36 36),Z813,Z813⟩,⟨(R u91 Z1591 91),(R Z6857 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7455,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z4404,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1095,Z5745,Z1095,Z1095⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z7001 u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2935 121),(R (R Z7619 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4766 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6316,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2358,(R (R Z7106 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3178,Z7835,Z3178,Z3178⟩⟩,⟨⟨Z721,(R (R (R Z4869 u8 8) u42 42) u72 72),Z721,Z721⟩,⟨Z1506,Z6729,Z1506,Z1506⟩,⟨(R (R Z2483 u104 104) u108 108),Z7364,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3465⟩,⟨⟨Z894,Z5178,Z894,Z894⟩,⟨Z1640,Z6883,Z1640,Z1640⟩,⟨(R u37 Z2708 37),Z7482,(R u37 Z2708 37),(R u37 Z2708 37)⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4536,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,(R Z5789 u42 42),Z1136,Z1136⟩,⟨(R (R Z2168 u74 74) u98 98),Z7026,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2953 57),Z7659,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z644 u141 141),(R (R Z4793 u8 8) u72 72),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u91 Z1380 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,Z7144,Z2381,Z2381⟩,Z3206⟩,⟨⟨Z759,(R (R Z4903 u8 8) u72 72),Z759,Z759⟩,⟨Z1529,Z6781,Z1529,Z1529⟩,⟨Z2563,Z7391,Z2563,Z2563⟩,Z3616⟩,⟨⟨Z926,(R (R Z5373 u36 36) u42 42),Z926,Z926⟩,⟨Z1658,Z6920,Z1658,Z1658⟩,⟨(R u120 Z2781 120),(R Z7504 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z5491,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6948,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2837 120),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4724,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1196 u85 85),Z6038,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R Z7069 u21 21) u85 85),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4827 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1404 27),Z6592,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2433 u103 103),Z7296,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3264⟩,⟨⟨Z790,Z5089,Z790,Z790⟩,⟨(R u27 Z1559 27),(R Z6821 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z7425,Z2639,Z2639⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R Z5677 u42 42),Z1027,Z1027⟩,⟨(R u101 Z1941 101),(R (R Z6969 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7600 u21 21) u85 85),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4749 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1234 120),Z6162,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2320 101),Z7092,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z7805 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z700,(R (R Z4856 u8 8) u72 72),Z700,Z700⟩,⟨Z1477,Z6688,Z1477,Z1477⟩,⟨Z2449,(R (R Z7331 u21 21) u85 85),Z2449,Z2449⟩,Z3300⟩,⟨⟨Z822,Z5143,Z822,Z822⟩,⟨(R u91 Z1598 91),(R Z6861 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2683,Z7460,Z2683,Z2683⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z4442,Z183,Z183⟩,⟨Z1109,(R (R Z5756 u36 36) u42 42),Z1109,Z1109⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),Z7007,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2939 121),(R (R Z7624 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,(R (R Z4776 u8 8) u72 72),Z608,Z608⟩,⟨Z1344,(R (R Z6352 u21 21) u85 85),Z1344,Z1344⟩,⟨Z2367,Z7113,Z2367,Z2367⟩,⟨Z3184,Z7846,Z3184,Z3184⟩⟩,⟨⟨Z726,(R (R Z4876 u8 8) u72 72),Z726,Z726⟩,⟨Z1510,Z6739,Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z7369,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3531⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5199 u42 42),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1644,Z6889,Z1644,Z1644⟩,⟨(R u101 Z2734 101),Z7488,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4550,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1140,(R Z5801 u42 42),Z1140,Z1140⟩,⟨(R u44 Z2175 44),Z7030,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),(R Z7665 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z650,(R (R Z4799 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1384 91),(R (R Z6434 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R Z7149 u104 104),Z2392,Z2392⟩,Z3210⟩,⟨⟨Z765,Z4914,Z765,Z765⟩,⟨Z1535,Z6790,Z1535,Z1535⟩,⟨(R Z2588 u98 98),Z7399,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3763⟩,⟨⟨Z931,(R Z5380 u36 36),Z931,Z931⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,⟨(R u120 Z2790 120),(R Z7531 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z5591,Z1001,Z1001⟩,⟨(R u101 Z1890 101),Z6955,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2858 u103 103),(R (R Z7575 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4732,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1200 u85 85),(R (R Z6052 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2284 37),Z7077,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3099 u108 108),Z7784,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z681,(R (R Z4836 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1424 91),(R Z6607 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R (R Z7307 u21 21) u85 85),Z2437,Z2437⟩,Z3270⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z5108,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u27 Z1566 27),Z6833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2645,Z7431,Z2645,Z2645⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4336 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R Z5714 u36 36),Z1032,Z1032⟩,⟨(R u37 Z1962 37),Z6976,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2915 57),(R (R Z7604 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4755 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1242 120),(R (R Z6244 u21 21) u85 85),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2332,(R (R Z7096 u21 21) u85 85),Z2332,Z2332⟩,⟨(R u121 Z3149 121),(R Z7809 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z707,(R (R (R Z4860 u8 8) u36 36) u72 72),Z707,Z707⟩,⟨(R Z1498 u85 85),Z6716,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2453 44),Z7337,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z828 u72 72),(R Z5150 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1621,Z6871,Z1621,Z1621⟩,⟨Z2688,(R Z7465 u104 104),Z2688,Z2688⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4476 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R Z5771 u36 36),Z1113,Z1113⟩,⟨(R u121 Z2100 121),(R Z7012 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4782 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),Z6378,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2371,Z7119,Z2371,Z2371⟩,Z3196⟩,⟨⟨Z747,(R (R Z4886 u8 8) u72 72),Z747,Z747⟩,⟨Z1515,Z6767,Z1515,Z1515⟩,⟨(R u121 Z2529 121),(R Z7374 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3575⟩,⟨⟨Z913,Z5314,Z913,Z913⟩,⟨Z1650,Z6896,Z1650,Z1650⟩,⟨Z2753,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2753,Z2753⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4582 u36 36),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1145 u85 85),Z5851,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2214,Z7034,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7676,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z660,(R (R (R Z4803 u8 8) u36 36) u72 72),Z660,Z660⟩,⟨(R u91 Z1389 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z7159,Z2411,Z2411⟩,Z3234⟩,⟨⟨Z772,(R Z5015 u36 36),Z772,Z772⟩,⟨Z1540,Z6800,Z1540,Z1540⟩,⟨(R Z2592 u98 98),Z7409,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3787⟩,⟨⟨Z935,Z5443,Z935,Z935⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6932,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u120 Z2794 120),(R Z7540 u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩,(R Z4152 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26595 ok26595)
