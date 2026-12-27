import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s34785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 7674737332057157451802) (lf 57349)) (node (lf 8412490009117514285188) (lf 1144019867797536832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 9371783744745506291740) (lf 1695939) (lf 1695939)) (node (lf 958563) (lf 891811143516471332) (lf 958563) (lf 958563))) (node (node (lf 40134926082057) (lf 878297595049787416) (lf 8191246189211708604484) (lf 40134926082057)) (node (lf 434227) (lf 1144039662764933220) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 9371729708147047514152) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 122053173428275) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 1116999920575774750) (lf 1677910035) (lf 1677910035)) (node (lf 4228341787) (lf 837768496401563700) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 1080987067548958766) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 8707754990291166740488) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777367054) (lf 1026916381881040942) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 8265006119719660945432) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 1144052859924365436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227973) (lf 1062927584767868942) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 16107266115) (lf 7674692301558441803812) (lf 1138823)) (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 8486466129995403804700) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 999902483382517820) (lf 1728691) (lf 1728691))) (node (node (lf 2195460) (lf 1135014318682636312) (lf 936857581526843462) (lf 2195460)) (node (lf 103916265447573) (lf 1144050657881211000) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1117024660258488360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180221) (lf 7231763262812585050120) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1261038683667202056) (lf 963877533915988008) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723570860061) (lf 138548129792072) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 1135039059573309492) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359007) (lf 7231790287708884205582) (lf 3359007) (lf 3359007))) (node (node (lf 12953313437) (lf 1008905281906409524) (lf 12953313437) (lf 12953313437)) (node (lf 811075) (lf 6862900449926877265948) (lf 811075) (lf 811075)) (node (lf 1117024664420122792) (lf 936823494652878856) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211601) (lf 8191093040436098662420) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 98965711314996) (lf 8191291207615796346916) (lf 172037)) (node (lf 163831125229602) (lf 1026938375871692886) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712209) (lf 6862945487022662680606) (lf 1712209) (lf 1712209)) (node (lf 16712114357) (lf 1112518863486812228) (lf 16712114357) (lf 16712114357))) (node (node (lf 114908697059465) (lf 954848892238331932) (lf 122054381518942) (lf 114908697059465)) (node (lf 1564851) (lf 1026906486611935260) (lf 1564851) (lf 1564851)) (node (lf 136354475966616) (lf 837768498280611892) (lf 136354475966616) (lf 136354475966616)) (node (lf 1148555360443547838) (lf 666607520231620616) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 32437673631771) (lf 107214464712756) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138605) (lf 1144039659342381156) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 1080980471687053376) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7231862345302922264590) (lf 3178801) (lf 3178801))) (node (node (lf 15101075609) (lf 963877535123947578) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 9297915703657241051164) (lf 1630279) (lf 1630279)) (node (lf 68726792478821) (lf 936847138313863182) (lf 68726792478821) (lf 68726792478821)) (node (lf 3375457) (lf 7674737328758622568468) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 126456924602470) (lf 7674737350748855124028) (lf 4764803079)) (node (lf 7449600047) (lf 1117015862219309152) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 9150422816960100646942) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623476) (lf 135802974634054) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 46732801187861) (lf 107213927727134) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 105564660170816) (lf 8120705081) (lf 8120705081)) (node (lf 8389353557) (lf 1117019162968784998) (lf 8389353557) (lf 8389353557)) (node (lf 3252619) (lf 738665114269679624) (lf 3252619) (lf 3252619))) (node (node (lf 4093878299) (lf 136352529481848) (lf 4093878299) (lf 4093878299)) (node (lf 4362592315) (lf 6862900447727854010392) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 1135039061720793172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 8191237152325639897102) (lf 3522871) (lf 3522871))) (node (node (lf 55528088969251) (lf 954868683447631936) (lf 55528088969251) (lf 55528088969251)) (node (lf 1477224663142154308) (lf 9150368772665060474908) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9298240007368016167116) (lf 1112503467102568468) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260781) (lf 7674584209669826576410) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155655) (lf 3506553) (lf 891797397205205018) (lf 155655)) (node (lf 1368103) (lf 123154631229512) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 1080969474154692636) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 999897534573559844) (lf 2023669) (lf 2023669))) (node (node (lf 9740205152083657170950) (lf 107212584845336) (lf 8191291225207982391364) (lf 9740205152083657170950)) (node (lf 1482931) (lf 1135033563021803622) (lf 1482931) (lf 1482931)) (node (lf 1098995421161226388) (lf 8486340035802906968104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 122057804218462) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610971) (lf 1135006071808557108) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658223678075989245982) (lf 1135039059170656302) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227925) (lf 8707800026287440527368) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 1116988374428614702) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 8265105198911463276568) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 806222407751811080) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211591) (lf 6936669407425293664276) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 85771571191836) (lf 846766898489557028) (lf 1204363)) (node (lf 3825541129) (lf 1035944475614822484) (lf 3825541129) (lf 3825541129)) (node (lf 7449731143) (lf 9150593952646429409308) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 1062952878165819452) (lf 8121131109) (lf 8121131109))) (node (node (lf 1215997190170861574) (lf 878288799225069596) (lf 999907977518104646) (lf 1215997190170861574)) (node (lf 134702859460757) (lf 756688309945958424) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950551) (lf 9372062974519473537064) (lf 16711950551) (lf 16711950551)) (node (lf 139105000128700) (lf 8707502788712033533960) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10268893321) (lf 1035935127954047016) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810909) (lf 1135023663994601556) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329681) (lf 1035930175722291258) (lf 70925010329681) (lf 70925010329681)) (node (lf 3522847) (lf 8707529813608332689422) (lf 3522847) (lf 3522847))) (node (node (lf 15100797081) (lf 131953476067380) (lf 15100797081) (lf 15100797081)) (node (lf 1859779) (lf 8264852999531353325596) (lf 1859779) (lf 1859779)) (node (lf 136355549839528) (lf 999897532694511624) (lf 136355549839528) (lf 136355549839528)) (node (lf 3359063) (lf 7231970434992514236436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 107215269789760) (lf 8707863092075386617892) (lf 4630683653)) (node (lf 130304812884133) (lf 1117010368419266646) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 837764099294576670) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547861) (lf 107764153057348) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 1026906486276390940) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 1144000076923781148) (lf 1564823) (lf 1564823)) (node (lf 1007707) (lf 1135006073687605300) (lf 1007707) (lf 1007707)) (node (lf 70927023841345) (lf 7305604282303086018568) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10404369013426366930962) (lf 11543863368) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472877) (lf 139654084034686) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 9371954901322555981888) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326257) (lf 8707601871202370748430) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880251736216) (lf 1026927929907249210) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98531217785703672605851654) (lf 1008900885000749084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 1062947927880466446) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539297) (lf 8191291198819703324692) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 136349106659448) (lf 891816088902877244) (lf 9597689991)) (node (lf 104465350049934) (lf 1135030264486920288) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 1080987066475216926) (lf 14295916691) (lf 14295916691)) (node (lf 2039993) (lf 1062963873282097232) (lf 2039993) (lf 2039993))) (node (node (lf 83418980840616371454885892) (lf 878307491057238046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 16107536528) (lf 12953526453) (lf 12953526453)) (node (lf 8389402653) (lf 1135043457082949752) (lf 8389402653) (lf 8389402653)) (node (lf 3547567) (lf 8191201120230085984264) (lf 3547567) (lf 3547567))) (node (node (lf 499741) (lf 139651064365182) (lf 499741) (lf 499741)) (node (lf 4228341791) (lf 1080956279746527256) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 1117024664016584800) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 7674737325460087685134) (lf 3506491) (lf 3506491))) (node (node (lf 10773348927599102173218) (lf 1008911878976176192) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 647235) (lf 7822230220953321111580) (lf 647235) (lf 647235)) (node (lf 9298226494919463764140) (lf 81371847311380) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211631) (lf 7231970438291049119770) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 936833393478991898) (lf 548883)) (node (lf 11342766243) (lf 16107266120) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 1008892084880998428) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 882808893070671932) (lf 2007219) (lf 2007219))) (node (node (lf 684626317392527492) (lf 1026904287253135384) (lf 8707863109667572662340) (lf 684626317392527492)) (node (lf 1482805) (lf 136355549569144) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9298023796645367906344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615725) (lf 129750358933612) (lf 8389615725) (lf 8389615725))) (node (node (lf 7895918115861830975622) (lf 878297596123529256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 1008911879311720512) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122609976598687) (lf 8486340042399976734772) (lf 122609976598687) (lf 122609976598687)) (node (lf 3473689) (lf 999873891449683976) (lf 3473689) (lf 3473689))) (node (node (lf 14966579343) (lf 1144009972192886830) (lf 14966579343) (lf 14966579343)) (node (lf 11806492703664705601592) (lf 9150593950447406153752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081639) (lf 806234502379896840) (lf 16712081639) (lf 16712081639)) (node (lf 3490121) (lf 8191048004439824875540) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 92368641548328) (lf 8707745998485074772004) (lf 1597587)) (node (lf 11342766217) (lf 1117009268907638868) (lf 11342766217) (lf 11342766217)) (node (lf 7449731087) (lf 9298185919634883772444) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 103366106546236) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105864873598982) (lf 783712106397941788) (lf 8707863116264642429008) (lf 9961593105864873598982)) (node (lf 466967) (lf 711654512695427100) (lf 466967) (lf 466967)) (node (lf 15101239449) (lf 95669054930990) (lf 15101239449) (lf 15101239449)) (node (lf 70927023824991) (lf 6051198663690790535176) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 1253525) (lf 1116999921246863400) (lf 1253525) (lf 1253525)) (node (lf 106115557187765) (lf 1026943870007279712) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843423) (lf 8486529196882861523002) (lf 1843423) (lf 1843423)) (node (lf 3408169) (lf 6936669404126758780942) (lf 3408169) (lf 3408169))) (node (node (lf 10537345169) (lf 1135006071473012788) (lf 10537345169) (lf 10537345169)) (node (lf 11953868501719538221060) (lf 9297870667660967264284) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 74774777544712) (lf 8255283307) (lf 8255283307)) (node (lf 3178845) (lf 8707709960891962720276) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 116561319952468) (lf 1062939680603734052) (lf 13221568645)) (node (lf 129754989961380) (lf 1144031966183538774) (lf 129754989961380) (lf 129754989961380)) (node (lf 132506252353681) (lf 1144008873956327454) (lf 132506252353681) (lf 132506252353681)) (node (lf 1040503) (lf 999907980940656710) (lf 1040503) (lf 1040503))) (node (node (lf 10403094675) (lf 131954482839580) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361316282518) (lf 1144001176435408926) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 131954281644096) (lf 16846151899) (lf 16846151899)) (node (lf 70926889590881) (lf 693629117995892744) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8043618172539944263818) (lf 123158389948512) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971869) (lf 6862891440528599253016) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134568224772871192612) (lf 9298276011418640646208) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473717) (lf 7305757407988951777294) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 1116994971498381370) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 6641611578635998052380) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127639725) (lf 78073916481550) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539301) (lf 8707863083279293595668) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10134610055) (lf 139647641542782) (lf 936852085176664124) (lf 10134610055)) (node (lf 104465350049934) (lf 1035953271707844708) (lf 104465350049934) (lf 104465350049934)) (node (lf 1744981) (lf 1008900885806055464) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 114361222676560) (lf 8389615707) (lf 8389615707))) (node (node (lf 117110136348821) (lf 1008893187278503966) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 810743600102408238) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846489042972) (lf 8412526041208705155118) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 12684861589) (lf 864786795295408174) (lf 12684861589) (lf 12684861589)) (node (lf 8523341855) (lf 8264925054926368129048) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 9372063005305799114848) (lf 134706081079461) (lf 134706081079461)) (node (lf 3350935) (lf 891790800135438350) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063587) (lf 1035933476740448320) (lf 99517145063587) (lf 99517145063587)) (node (lf 876611) (lf 9297969746852769595420) (lf 876611) (lf 876611)) (node (lf 13503584176538450182222) (lf 936847139119169562) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342703) (lf 846761399723458586) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1062934181837635610) (lf 1138821)) (node (lf 11745419399) (lf 138547794247752) (lf 11745419399) (lf 11745419399)) (node (lf 15906480325) (lf 8412670146501176623132) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 936852088599216188) (lf 2056403) (lf 2056403))) (node (node (lf 756688309946753156) (lf 131954482806808) (lf 1062957272789778500) (lf 756688309946753156)) (node (lf 93091568025198314593337364) (lf 139654084452478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 1080987067146305576) (lf 14430134423) (lf 14430134423)) (node (lf 8658067517) (lf 5460875831733246869512) (lf 8658067517) (lf 8658067517))) (node (node (lf 1261021641035644936) (lf 878307491728326696) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738222026781) (lf 1144019868133081152) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 9298023803242437673012) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195163) (lf 74775381524488) (lf 3195163) (lf 3195163))) (node (node (lf 122608365592719) (lf 107214463893556) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 9298275989428408090648) (lf 1597507) (lf 1597507)) (node (lf 16175112361) (lf 1112496869227397128) (lf 16175112361) (lf 16175112361)) (node (lf 3260747) (lf 6936714443421567451156) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73733) (lf 13087637648) (lf 8191246171619522560036) (lf 73733)) (node (lf 12416524425) (lf 1144030866671910996) (lf 12416524425) (lf 12416524425)) (node (lf 14966972615) (lf 1144046257217454108) (lf 14966972615) (lf 14966972615)) (node (lf 7852433461) (lf 936856486645727300) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600842263877932630150) (lf 864776899690758172) (lf 1062963869859545168) (lf 7600842263877932630150)) (node (lf 1564857) (lf 837755302262030364) (lf 1564857) (lf 1564857)) (node (lf 123159665344664) (lf 131953073684526) (lf 123159665344664) (lf 123159665344664)) (node (lf 115457138711704186634616894) (lf 7674512142180183867400) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393353) (lf 1144021519011135528) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665325) (lf 1135030261064368224) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778806307) (lf 9298276008120105762874) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 8191048001141289992206) (lf 3162411) (lf 3162411))) (node (node (lf 15100780689) (lf 864793392365174842) (lf 15100780689) (lf 15100780689)) (node (lf 954875284410613892) (lf 7822176177757792567324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909419) (lf 806234502782550030) (lf 909419) (lf 909419)) (node (lf 3342685) (lf 8191237155624174780436) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1105927) (lf 123158389719136) (lf 8191237177614407335996) (lf 1105927)) (node (lf 385039) (lf 1035951072684589152) (lf 385039) (lf 385039)) (node (lf 8855446076609906966672) (lf 837756396941819934) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2089207) (lf 108863664537670) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1026913083681701928) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868826) (lf 16107536456) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14167680482238421270592) (lf 7674584199774221926408) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1946378261) (lf 16107536523) (lf 1946378261) (lf 1946378261)) (node (lf 9298023808194401697948) (lf 1080949682676662296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789637) (lf 1135030259721961544) (lf 15369789637) (lf 15369789637)) (node (lf 3408183) (lf 846754802653691918) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 1144016569262653498) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 8264925057125391384604) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 806234503185203220) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539303) (lf 1062930884510711828) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13356032135) (lf 878294296514854936) (lf 1062952873535307836) (lf 13356032135)) (node (lf 20401471528) (lf 1117018065000661092) (lf 20401471528) (lf 20401471528)) (node (lf 12544308434414017740820) (lf 1144008874627416104) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8255135803) (lf 114361222824016) (lf 8255135803) (lf 8255135803))) (node (node (lf 7822230218758660702340) (lf 1035935127282958366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 1026916382216585262) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701915) (lf 864786790799114286) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 882780301137838088) (lf 3260685) (lf 3260685))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 9297969744653746339864) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 9372063007504822370404) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 936826796409225230) (lf 3522881) (lf 3522881))) (node (node (lf 125906229469349) (lf 1116998270033264704) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 8412553052910864777244) (lf 1679555) (lf 1679555)) (node (lf 13503584176538181550126) (lf 98416626352154) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473779) (lf 8191237158922709663770) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 8191246166121964421146) (lf 155653)) (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 864776895194464284) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 936847139790258212) (lf 958547) (lf 958547))) (node (node (lf 9740061028098481635332) (lf 878300893584719896) (lf 8707755023276515573828) (lf 9740061028098481635332)) (node (lf 483379) (lf 131956831969382) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 1080962877890134056) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 122057804071006) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080579607) (lf 1134993976845107230) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 864790094165835828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 9150593962542034059310) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 891787500392595464) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1026927929101942830) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 9298023787849274884120) (lf 17114325167) (lf 17114325167)) (node (lf 15504007367) (lf 9372081032898448162936) (lf 15504007367) (lf 15504007367)) (node (lf 3293509) (lf 1062927585975828494) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204359) (lf 83572548526104) (lf 8191201135623248773156) (lf 1204359)) (node (lf 2751782921) (lf 1008922877850550356) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 8412724189696705167388) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 999902479355985980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2195484) (lf 1143997877564981272) (lf 936857582734803014) (lf 2195484)) (node (lf 101716973625493) (lf 1144052853146370172) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 1135039058768003112) (lf 15101255893) (lf 15101255893)) (node (lf 139104664527037) (lf 7305550239107557474312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893333) (lf 1008898684836642856) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 139647641436232) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 9298276004821570879540) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 7305577264003856629774) (lf 3408159) (lf 3408159))) (node (node (lf 15100797085) (lf 1008913530995081268) (lf 15100797085) (lf 15100797085)) (node (lf 1614019) (lf 7084261378811794538524) (lf 1614019) (lf 1614019)) (node (lf 131956832239784) (lf 936847137911209992) (lf 131956832239784) (lf 131956832239784)) (node (lf 3293521) (lf 8707601874500905631764) (lf 3293521) (lf 3293521)))) (node (node (node (lf 303109) (lf 107214464483380) (lf 8707800041680603316260) (lf 303109)) (node (lf 163834346455074) (lf 131955757768790) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513262256791076936) (lf 1080956280149180446) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549861) (lf 107759522054195) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940559) (lf 954870333855924252) (lf 129750962913388) (lf 14026940559)) (node (lf 1466535) (lf 131951865495580) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 864790096044884020) (lf 1794139) (lf 1794139)) (node (lf 140204243140798) (lf 6051225685288554807304) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 107214867365946) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557138589) (lf 1144040758854008934) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162520133) (lf 1080987068756918336) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211569) (lf 7305649321597894688782) (lf 3211569) (lf 3211569))) (node (node (lf 15101075601) (lf 1008908580441292858) (lf 15101075601) (lf 15101075601)) (node (lf 56630687899719) (lf 9371702679952213475356) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441399517284) (lf 1112503466699915278) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440993) (lf 8707754996888236507156) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543626759) (lf 16107307147) (lf 8191246184813662093372) (lf 1543626759)) (node (lf 7449468943) (lf 1117015865977405536) (lf 7449468943) (lf 7449468943)) (node (lf 6107603027) (lf 9297996769550045495326) (lf 6107603027) (lf 6107603027)) (node (lf 13872528070710259515448) (lf 999913478498795600) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 810734803673841694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825541145) (lf 11543904328) (lf 3825541145) (lf 3825541145)) (node (lf 8389353501) (lf 136355549380728) (lf 8389353501) (lf 8389353501)) (node (lf 3318163) (lf 7231970428395444469768) (lf 3318163) (lf 3318163))) (node (node (lf 4093878293) (lf 138550008963196) (lf 4093878293) (lf 4093878293)) (node (lf 4362592287) (lf 8264852997332330070040) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1144046260975550548) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 8707745986390446866446) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275619) (lf 954870336271843392) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477220814650114056) (lf 9297942725255005323292) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9298240007368016167084) (lf 1062947928283119636) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309933) (lf 8191093043734633545754) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 286727) (lf 3539321) (lf 8191291202118238208026) (lf 286727)) (node (lf 3154452519) (lf 123158389325896) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 9150449837458353291292) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 1062947929356861476) (lf 2056437) (lf 2056437))) (node (node (lf 9740205152083657170948) (lf 954870333587488792) (lf 8707800059272789360708) (lf 9740205152083657170948)) (node (lf 1532083) (lf 1144040758518464614) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1080966176425066536) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 135804585246814) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 94569275416616) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 864793392700719162) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 1144046258425413678) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375385) (lf 936823496666382344) (lf 3375385) (lf 3375385))) (node (node (lf 10671546511) (lf 1116999921649516590) (lf 10671546511) (lf 10671546511)) (node (lf 8657575999) (lf 9298122867041077215256) (lf 8657575999) (lf 8657575999)) (node (lf 16175128805) (lf 1112467182413004808) (lf 16175128805) (lf 16175128805)) (node (lf 3227975) (lf 7231817312605183361044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 107212853870620) (lf 7305793448880598712356) (lf 1335435)) (node (lf 10920724715757726105608) (lf 131955623551060) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5302181903) (lf 9298167905236374257692) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 1062952874139287612) (lf 8121131093) (lf 8121131093))) (node (node (lf 1216014782356905990) (lf 878294296783290396) (lf 1062958371093446726) (lf 1216014782356905990)) (node (lf 9002857885867424759972) (lf 94568201715736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 9372080988917983051816) (lf 15101255833) (lf 15101255833)) (node (lf 139105000063164) (lf 639585921259388936) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1253527) (lf 131952670761000) (lf 1253527) (lf 1253527)) (node (lf 11658900736126696767516) (lf 1008923973939626070) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838161) (lf 8486511182484352008250) (lf 8657838161) (lf 8657838161)) (node (lf 3227941) (lf 666610817558544398) (lf 3227941) (lf 3227941))) (node (node (lf 12953313425) (lf 131954483036212) (lf 12953313425) (lf 12953313425)) (node (lf 1613893) (lf 8412426952121298173980) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1062947927477813256) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 7305757411287486660628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 9664815176) (lf 999889284612472868) (lf 4630814725)) (node (lf 12617883812) (lf 1135024763170685014) (lf 12617883812) (lf 12617883812)) (node (lf 184724396580936) (lf 1026915283644481566) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443547829) (lf 135802840416324) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 1026927927893983260) (lf 1812111379) (lf 1812111379)) (node (lf 2023615) (lf 963857191340261406) (lf 2023615) (lf 2023615)) (node (lf 745499) (lf 864793394579767354) (lf 745499) (lf 745499)) (node (lf 70927023808609) (lf 7674539163777948139528) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 102815008792731) (lf 13087637576) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472861) (lf 1144050654458658936) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328208785445) (lf 1117024661869101120) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375413) (lf 738668411596603406) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880251736208) (lf 1035935129162006586) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821732469624815622) (lf 131952939335708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 200119438647396) (lf 98415821045774) (lf 200119438647396) (lf 200119438647396)) (node (lf 3375461) (lf 8707800032884510294036) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10134560903) (lf 136352529252472) (lf 8191291220809935880252) (lf 10134560903)) (node (lf 12752117926) (lf 1144037459983581280) (lf 12752117926) (lf 12752117926)) (node (lf 14698602707) (lf 9150593953745941037086) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 1062963869255565392) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 954870333990141982) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 136350985748600) (lf 12416622761) (lf 12416622761)) (node (lf 8389304349) (lf 1144050656337707128) (lf 8389304349) (lf 8389304349)) (node (lf 3383707) (lf 8707709954294892953608) (lf 3383707) (lf 3383707))) (node (node (lf 10537361557) (lf 810743599766863918) (lf 10537361557) (lf 10537361557)) (node (lf 8523341883) (lf 810742501127651352) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 1135039062526099552) (lf 16443547813) (lf 16443547813)) (node (lf 3277117) (lf 8191246159524894654478) (lf 3277117) (lf 3277117))) (node (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 745551) (lf 8264952078723155656732) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 806234503587856410) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260783) (lf 7674692296060883664922) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 8707863086577828479002) (lf 548899)) (node (lf 11745435815) (lf 16107724872) (lf 11745435815) (lf 11745435815)) (node (lf 8634058124478226382986) (lf 131951864905756) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056439) (lf 1112496872717058108) (lf 2056439) (lf 2056439))) (node (node (lf 756683911430455428) (lf 1026927927625547800) (lf 999906876798517316) (lf 756683911430455428)) (node (lf 33538661720085) (lf 138554572365948) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 9371810772940340330536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067573) (lf 135805524623468) (lf 8658067573) (lf 8658067573))) (node (node (lf 1253401) (lf 878300894658461736) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 131954281414720) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 9150422829054728552500) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490073) (lf 999873892657643528) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 1144021519413788718) (lf 14966841503) (lf 14966841503)) (node (lf 12953575613) (lf 9298167903037351002136) (lf 12953575613) (lf 12953575613)) (node (lf 16175128745) (lf 846775145363636232) (lf 16175128745) (lf 16175128745)) (node (lf 3539273) (lf 8707556838504631844884) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1597603) (lf 107213659177000) (lf 882795694300626980) (lf 1597603)) (node (lf 101716168319113) (lf 1135023663659057236) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448519) (lf 9371972895929856196636) (lf 14027448519) (lf 14027448519)) (node (lf 8389566517) (lf 135802303545404) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938927759) (lf 878297595318222876) (lf 999913473868283984) (lf 96217938927759)) (node (lf 319511) (lf 756690508969213980) (lf 319511) (lf 319511)) (node (lf 16711852185) (lf 954858790057574446) (lf 16711852185) (lf 16711852185)) (node (lf 70927023726687) (lf 6936642379230459625480) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101715094446217) (lf 1134999474403246120) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 1035951069262037088) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321425) (lf 9298185936127558189114) (lf 15101321425) (lf 15101321425)) (node (lf 3457321) (lf 7231817309306648477710) (lf 3457321) (lf 3457321))) (node (node (lf 12953297049) (lf 1135014320561684532) (lf 12953297049) (lf 12953297049)) (node (lf 11953940559313576148996) (lf 774711505353768988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893035) (lf 135798813736968) (lf 893035) (lf 893035)) (node (lf 3195229) (lf 846758102396534804) (lf 3195229) (lf 3195229)))) (node (node (node (lf 11074183301) (lf 117657408987222) (lf 90168544313380) (lf 11074183301)) (node (lf 129754989961380) (lf 1026943869671735392) (lf 129754989961380) (lf 129754989961380)) (node (lf 1080987069898670284) (lf 8264925058224903012382) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974951) (lf 1062958375723958342) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 94569275457576) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1116998272247857216) (lf 14967070875) (lf 14967070875)) (node (lf 70926889590849) (lf 6936714436824497684488) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8043618171440365453450) (lf 125355869429860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 7084252369413516525592) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604253569890156580) (lf 9372062987713613070400) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506485) (lf 7674692289463813898254) (lf 3506485) (lf 3506485))) (node (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 6862972507520915324956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 135799216537614) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359079) (lf 999880488519450644) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11208351879) (lf 139651064135806) (lf 8707863105269526151228) (lf 11208351879)) (node (lf 104465350049934) (lf 131956697292900) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933445) (lf 131952939434024) (lf 5704933445) (lf 5704933445)) (node (lf 8389615675) (lf 114357196144720) (lf 8389615675) (lf 8389615675))) (node (node (lf 6641530511650192507012) (lf 1008913529518686238) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 837765197866680366) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846086340636) (lf 9297969756748374245422) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765))) (node (node (lf 103364630364308) (lf 878307492130979886) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575611) (lf 9371729699350954491928) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 9372081019704308629600) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 8191291195521168441358) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499043) (lf 1035935129564659776) (lf 99517413499043) (lf 99517413499043)) (node (lf 876635) (lf 7084387479601361141788) (lf 876635) (lf 876635)) (node (lf 13503584176538450182190) (lf 999897533902471194) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3482023) (lf 846761400931418138) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1062934183045595162) (lf 1204357)) (node (lf 15503581351) (lf 138551552344136) (lf 15503581351) (lf 15503581351)) (node (lf 129756332400836) (lf 1080980469271134236) (lf 129756332400836) (lf 129756332400836)) (node (lf 2056371) (lf 936852084572684348) (lf 2056371) (lf 2056371))) (node (node (lf 1171595) (lf 1116976279800709144) (lf 107760730357828) (lf 1171595)) (node (lf 93091568007182266614972436) (lf 1135043454868357240) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038151) (lf 9150593959243499175976) (lf 14967038151) (lf 14967038151)) (node (lf 8389566573) (lf 5682236760618164142088) (lf 8389566573) (lf 8389566573))) (node (node (lf 1261038683667218452) (lf 107213658587176) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 123154966773832) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 9298122882434240004148) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277083) (lf 5682263785514463297550) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140077751713934) (lf 954862086377865268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9372080980121890029592) (lf 565315) (lf 565315)) (node (lf 16711983273) (lf 891787497708085256) (lf 16711983273) (lf 16711983273)) (node (lf 3293515) (lf 7231862348601457147924) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 95667176431662) (lf 8707755005684329529380) (lf 1409359877)) (node (lf 828755251310133384) (lf 1008923973604081750) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893165199) (lf 9298275991627431346204) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 1112503470323793988) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842271574581174410) (lf 878307490923020316) (lf 114357800124496) (lf 7600842271574581174410)) (node (lf 1515687) (lf 85771571232796) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 1116988376643207214) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204578693311) (lf 8191020976244990836744) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1253513) (lf 95669055479854) (lf 1253513) (lf 1253513)) (node (lf 139100906021045) (lf 1144037460319125600) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 1008911876090298432) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 8707556835206096961550) (lf 3195179) (lf 3195179))) (node (node (lf 15101075613) (lf 878307492936286266) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878448541828) (lf 8264898035527627112476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726115) (lf 882803942785318926) (lf 15906726115) (lf 15906726115)) (node (lf 3162463) (lf 8707745989688981749780) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1006706695) (lf 125353990381668) (lf 8707746011679214305340) (lf 1006706695)) (node (lf 909359) (lf 131956428857440) (lf 909359) (lf 909359)) (node (lf 1080987069898670224) (lf 8264979101420431556638) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023655) (lf 108859638005830) (lf 2023655) (lf 2023655))) (node (node (lf 29139004497941) (lf 1144000076588236828) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 131952670801960) (lf 8120639541) (lf 8120639541)) (node (lf 6510305365) (lf 131955758039126) (lf 6510305365) (lf 6510305365)) (node (lf 3162371) (lf 8191093033839028895752) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 16107536451) (lf 1946378261) (lf 1946378261)) (node (lf 9298023808194401632412) (lf 9150287705672744402968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789605) (lf 1144037459110920264) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 846754803861651470) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 1144021520219095098) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 8412499009715336232988) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 882803943187972116) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178861) (lf 81372451291156) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7305658333200028598407) (lf 94568201674776) (lf 1062952874743267388) (lf 7305658333200028598407)) (node (lf 20401618990) (lf 1135032459752079460) (lf 20401618990) (lf 20401618990)) (node (lf 14295916741) (lf 7084333443002902364200) (lf 14295916741) (lf 14295916741)) (node (lf 17114833147) (lf 114357800198224) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957683957892) (lf 131951999672350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 1035923581471342638) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 1008901980485648430) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 882780302345797640) (lf 3293453) (lf 3293453))) (node (node (lf 52228882882575) (lf 963877534318641198) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 8264979098121896673304) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 9372081021903331885156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 8707863079980758712334) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1116999922857476160) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794253) (lf 8486340029205837201436) (lf 1794253) (lf 1794253)) (node (lf 16175177937) (lf 846775147242684452) (lf 16175177937) (lf 16175177937)) (node (lf 3539315) (lf 8707745992987516633114) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 8707755000186771390490) (lf 286725)) (node (lf 8412526040113556504708) (lf 116561319460936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 7896071240443822080028) (lf 1925327) (lf 1925327)) (node (lf 1007699) (lf 936838890433151012) (lf 1007699) (lf 1007699))) (node (node (lf 9740205143286557491204) (lf 864774700667502616) (lf 891820485741428804) (lf 9740205143286557491204)) (node (lf 417827) (lf 1117019160754192486) (lf 417827) (lf 417827)) (node (lf 16443416725) (lf 9297969753449839362088) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 122053777539166) (lf 17114816731) (lf 17114816731))) (node (node (lf 1677910023) (lf 1135014319085289502) (lf 1677910023) (lf 1677910023)) (node (lf 105016045559963) (lf 1008905282241953844) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 8486529190285791756334) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293455) (lf 891787501600555016) (lf 3293455) (lf 3293455))) (node (node (lf 10671579279) (lf 1035935128356700206) (lf 10671579279) (lf 10671579279)) (node (lf 17114325151) (lf 9371810764144247308312) (lf 17114325151) (lf 17114325151)) (node (lf 15504007335) (lf 114361222750288) (lf 15504007335) (lf 15504007335)) (node (lf 3342661) (lf 78073916407822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 107212585435160) (lf 8707709969688055742500) (lf 1335431)) (node (lf 3825541157) (lf 1026937272601968724) (lf 3825541157) (lf 3825541157)) (node (lf 5436465167) (lf 8486511165991677591580) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 1112511166368432188) (lf 2007157) (lf 2007157))) (node (node (lf 17985404932) (lf 1144021517937393688) (lf 8707863110767084290118) (lf 17985404932)) (node (lf 103915996881045) (lf 1144052856904466556) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 1144046258022760488) (lf 16711868629) (lf 16711868629)) (node (lf 139105000128748) (lf 7674485120582419595272) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 84122774184073) (lf 1008913530189774888) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311925) (lf 1008922874427998292) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 1080969476167958586) (lf 6510338129) (lf 6510338129)) (node (lf 3440927) (lf 7674512145478718750734) (lf 3440927) (lf 3440927))) (node (node (lf 10671562897) (lf 1026927929504596020) (lf 10671562897) (lf 10671562897)) (node (lf 1630403) (lf 7822131141761518780444) (lf 1630403) (lf 1630403)) (node (lf 136354878750888) (lf 936823497270362120) (lf 136354878750888) (lf 136354878750888)) (node (lf 3342673) (lf 738671710131486740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 565253) (lf 107214867136570) (lf 936838889829171236) (lf 565253)) (node (lf 163834346553390) (lf 131955758227542) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513262256791076936) (lf 783720903766032414) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 107764152909892) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026940553) (lf 1008892087766876188) (lf 14026940553) (lf 14026940553)) (node (lf 1466519) (lf 1116978479159509020) (lf 1466519) (lf 1466519)) (node (lf 778331) (lf 131953476337716) (lf 778331) (lf 778331)) (node (lf 70927023841401) (lf 6936669400828223897608) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10404368998033204142098) (lf 105564660129856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 136355549151352) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520101) (lf 9150593972437638709312) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 7674584203072756809742) (lf 3244337) (lf 3244337))) (node (node (lf 864778000343957648) (lf 1008913531397734458) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 98531217821735768226848834) (lf 864785696924631068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 200118431989860) (lf 999897533097164814) (lf 200118431989860) (lf 200118431989860)) (node (lf 3490145) (lf 891794097462362132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 16107307075) (lf 8707755018878469062716) (lf 2617368583)) (node (lf 3154436111) (lf 1135030260728823904) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 8265096195010743402526) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583224) (lf 1112511167710609488) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 83418980732527781374738436) (lf 878300893987373086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 123156846215264) (lf 8120639529) (lf 8120639529)) (node (lf 8389402709) (lf 138554572636284) (lf 8389402709) (lf 8389402709)) (node (lf 3416479) (lf 7305757404690416893960) (lf 3416479) (lf 3416479))) (node (node (lf 237589) (lf 138551552737404) (lf 237589) (lf 237589)) (node (lf 8523358271) (lf 9297870665461944008728) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1135039061855010902) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 882783599672721422) (lf 3391803) (lf 3391803))) (node (node (lf 55528894308389) (lf 963875882702389312) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142154248) (lf 9371729701549977747484) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8855504637150434525356) (lf 81371242848276) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342701) (lf 738675008666370074) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 8707800036183045177370) (lf 548871)) (node (lf 6912548903) (lf 125357412614216) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 9298023790048298139676) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 98417297440804) (lf 2007267) (lf 2007267))) (node (node (lf 92919001391241) (lf 1008889888743620632) (lf 936856482015215684) (lf 92919001391241)) (node (lf 1466531) (lf 1144040762276560998) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 8265006128515753967656) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034554964132026) (lf 129749754937395) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429708439) (lf 107213927809064) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261234) (lf 131953878761530) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 9298276001523035996206) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408153) (lf 936823497874341896) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 1135002772938129454) (lf 14966579351) (lf 14966579351)) (node (lf 8657575997) (lf 8412724187497681911832) (lf 8657575997) (lf 8657575997)) (node (lf 16711999717) (lf 806225706286743560) (lf 16711999717) (lf 16711999717)) (node (lf 3408201) (lf 7305604288900155785236) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597579) (lf 86871083409438) (lf 7674728330355460833316) (lf 1597579)) (node (lf 92919941079177) (lf 131955624009812) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 9371954881531346681884) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 1112518862949941308) (lf 8121131061) (lf 8121131061))) (node (node (lf 1216014783430647814) (lf 94568470110236) (lf 1062958372301406278) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 783709907710230552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 810743601981456430) (lf 16711868569) (lf 16711868569)) (node (lf 139104597409980) (lf 639585922467348488) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10268876937) (lf 131954482937896) (lf 10268876937) (lf 10268876937)) (node (lf 11658900734477227950108) (lf 1135024763506229334) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1585337444088922192) (lf 1080987068354265146) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3309861) (lf 666610818766503950) (lf 3309861) (lf 3309861))) (node (node (lf 15100797073) (lf 1116991672963498036) (lf 15100797073) (lf 15100797073)) (node (lf 55531042054213) (lf 1080950782456741916) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449976939) (lf 74774173081608) (lf 7449976939) (lf 7449976939)) (node (lf 3424599) (lf 7674692292762348781588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 13087408200) (lf 999889285820432420) (lf 10000343173)) (node (lf 15839109284) (lf 1135024766928781398) (lf 15839109284) (lf 15839109284)) (node (lf 132505178595473) (lf 1035922482899238942) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443416757) (lf 936857586157355078) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812127763) (lf 131951865454620) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 1008893187614048286) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 1135009372222488634) (lf 6376087579) (lf 6376087579)) (node (lf 70927023808577) (lf 8707556831907562078216) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6862900449933387776138) (lf 116561320181844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996946589) (lf 1144052853481914492) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382426180) (lf 1135039060378615872) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391797) (lf 738668412804562958) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880251703440) (lf 131953878720570) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 98531217821735768159698950) (lf 1135001674567352348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 78073915924494) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391845) (lf 936830093736149012) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11208302727) (lf 138548129915004) (lf 8707800054874742849596) (lf 11208302727)) (node (lf 11745411214) (lf 1144037463741677664) (lf 11745411214) (lf 11745411214)) (node (lf 14430134419) (lf 9298167906335885885470) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 1112518864292118608) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108525703317) (lf 963857191004717086) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 138550009004156) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489043028) (lf 1144052855360962684) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3211529) (lf 846751504118808584) (lf 3211529) (lf 3211529))) (node (node (lf 12684861595) (lf 878300895061114926) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 131952939302936) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 1144046261780856928) (lf 15369543845) (lf 15369543845)) (node (lf 3309885) (lf 8707754993589701623822) (lf 3309885) (lf 3309885))) (node (node (lf 10773348927599102173188) (lf 1026926277485690944) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 876623) (lf 1080962877084827676) (lf 876623) (lf 876623)) (node (lf 61030076833839) (lf 882803943590625306) (lf 61030076833839) (lf 61030076833839)) (node (lf 3285391) (lf 8191201130125690634266) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 999883787054333978) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 136348770959432) (lf 15503532199) (lf 15503532199)) (node (lf 14027432133) (lf 1134992876326420508) (lf 14027432133) (lf 14027432133)) (node (lf 2023635) (lf 891816092325429308) (lf 2023635) (lf 2023635))) (node (node (lf 756688309476966532) (lf 1035935126880305176) (lf 999906878006476868) (lf 756688309476966532)) (node (lf 93089501971846011145191444) (lf 138554572824700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967038163) (lf 8265096200508301541416) (lf 14967038163) (lf 14967038163)) (node (lf 8658067565) (lf 129754385612908) (lf 8658067565) (lf 8658067565))) (node (node (lf 13745439023113) (lf 878304193193394216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1116998270368809024) (lf 1548349) (lf 1548349)) (node (lf 140202699514015) (lf 9297996781644673400884) (lf 140202699514015) (lf 140202699514015)) (node (lf 3522841) (lf 1062924286232985608) (lf 3522841) (lf 3522841))) (node (node (lf 122606218076303) (lf 864790093830291508) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559225) (lf 9371954879332323426328) (lf 12953559225) (lf 12953559225)) (node (lf 16711999657) (lf 882780298319126536) (lf 16711999657) (lf 16711999657)) (node (lf 3162443) (lf 693635713857699860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 11543904395) (lf 882795695508586532) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1135023667417153620) (lf 12416524453) (lf 12416524453)) (node (lf 14966989007) (lf 1117024659453181980) (lf 14966989007) (lf 14966989007)) (node (lf 7852564565) (lf 891820490371940420) (lf 7852564565) (lf 7852564565))) (node (node (lf 6420178585566483398790) (lf 810733704162213916) (lf 999913475076243536) (lf 6420178585566483398790)) (node (lf 93696104730989123072213014) (lf 94568470151196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 1008901985586118702) (lf 16711950489) (lf 16711950489)) (node (lf 70927023595583) (lf 7231790284410349322248) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 10268876937) (lf 1135014319756378152) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187741) (lf 131956428898400) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843409) (lf 9150620990736868098106) (lf 1843409) (lf 1843409)) (node (lf 3506473) (lf 7305604285601620901902) (lf 3506473) (lf 3506473))) (node (node (lf 15100780697) (lf 1144013270727770164) (lf 15100780697) (lf 15100780697)) (node (lf 11953940565910645915652) (lf 6862945485923151052828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 98415418540040) (lf 7449960547) (lf 7449960547)) (node (lf 3277149) (lf 7305793440084505690132) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221666949) (lf 117660831580246) (lf 7305793462074738245692) (lf 13221666949)) (node (lf 1433647) (lf 1026943873429831776) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 6862999530218191224862) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974935) (lf 1112518863621029958) (lf 974935) (lf 974935))) (node (node (lf 10403111059) (lf 1116999920441557020) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 783718703803252776) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 1135012670757371968) (lf 14698569883) (lf 14698569883)) (node (lf 70926889394241) (lf 7231862342004387381256) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8043618172539877081226) (lf 125357413204068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084401006900703232156) (lf 7822122132363240767512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382180388) (lf 9372081002112122585152) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522869) (lf 8191201123528620867598) (lf 3522869) (lf 3522869))) (node (node (lf 319523) (lf 1135009370007896122) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 7822203199355556839452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 806229005626982420) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408231) (lf 999880489727410196) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13355835527) (lf 702645114081869848) (lf 999902478752006204) (lf 13355835527)) (node (lf 4362461225) (lf 131956697751652) (lf 4362461225) (lf 4362461225)) (node (lf 7852433477) (lf 1116987276863143976) (lf 7852433477) (lf 7852433477)) (node (lf 8523833403) (lf 135803645575248) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822122132367603810436) (lf 1026907585788018718) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 95667175882798) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846488993820) (lf 8412553062806469427246) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 95666840338478) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 6862999526919656341528) (lf 12953575599) (lf 12953575599)) (node (lf 134705543946405) (lf 1135039062794535012) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440961) (lf 8707800029585975410702) (lf 3440961) (lf 3440961))) (node (node (lf 99517413531813) (lf 131954281373760) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188972610) (lf 837755297430192156) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503516619794991923246) (lf 1062947928685772826) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359091) (lf 7305793443383040573466) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 84670986174490) (lf 1335429)) (node (lf 15503515783) (lf 139647305891912) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 9150539909450900865052) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1112503469786923068) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 1116999920173121560) (lf 8191291226307494019142) (lf 1269899)) (node (lf 93091568025196665124454420) (lf 1135043458626453624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967038103) (lf 9298167911833444024360) (lf 14967038103) (lf 14967038103)) (node (lf 8389500989) (lf 6051171642093026263048) (lf 8389500989) (lf 8389500989))) (node (node (lf 10330428896601853558792) (lf 954855489308098600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504349) (lf 125353990062152) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 1080987067951611956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293467) (lf 6051198666989325418510) (lf 3293467) (lf 3293467))) (node (node (lf 10671595673) (lf 954870335466537012) (lf 10671595673) (lf 10671595673)) (node (lf 581699) (lf 774706007795548188) (lf 581699) (lf 581699)) (node (lf 16712081577) (lf 891811141637423112) (lf 16712081577) (lf 16712081577)) (node (lf 3342667) (lf 7305649324896429572116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 95667175841838) (lf 891802893555384356) (lf 2483101701)) (node (lf 3959808035) (lf 1008923977362178134) (lf 3959808035) (lf 3959808035)) (node (lf 14966972559) (lf 9372062967922403770396) (lf 14966972559) (lf 14966972559)) (node (lf 16712114405) (lf 999906881429028932) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574514024582) (lf 85771235688476) (lf 1062971565232980062) (lf 7600842271574514024582)) (node (lf 1515671) (lf 954848892573876252) (lf 1515671) (lf 1515671)) (node (lf 136353804877976) (lf 1135002775152721966) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204511772894) (lf 8707529810309797806088) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1515673) (lf 107214062059566) (lf 1515673) (lf 1515673)) (node (lf 139100906021037) (lf 1035953268285292644) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 1135012667535720512) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 693632415322816526) (lf 3309867) (lf 3309867))) (node (node (lf 12953264273) (lf 107214866546746) (lf 12953264273) (lf 12953264273)) (node (lf 1026937276495052932) (lf 1080956280014962716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 891811142040076302) (lf 16846266603) (lf 16846266603)) (node (lf 3277151) (lf 882786898207604756) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1543577607) (lf 125357412974692) (lf 882808888440160316) (lf 1543577607)) (node (lf 3154436111) (lf 131956428505155) (lf 3154436111) (lf 3154436111)) (node (lf 1080987069898653840) (lf 8412553054010376405022) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023639) (lf 135802974486598) (lf 2023639) (lf 2023639))) (node (node (lf 46731190542357) (lf 1144021518205829148) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543145) (lf 1116985076229275688) (lf 4362543145) (lf 4362543145)) (node (lf 8389402715) (lf 131956429127776) (lf 8389402715) (lf 8389402715)) (node (lf 3187075) (lf 8707601867903835865096) (lf 3187075) (lf 3187075))) (node (node (lf 4093878299) (lf 16107724972) (lf 4093878299) (lf 4093878299)) (node (lf 9298010295745849426076) (lf 9297861658262689251352) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681093) (lf 138554572243016) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473719) (lf 7305793436785970806798) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 105562444988480) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8486285986010308657180) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 891811142442729492) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195245) (lf 6936714446720102334490) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 107213927677976) (lf 103362683846716) (lf 1122313)) (node (lf 20401618984) (lf 1135032463510175844) (lf 20401618984) (lf 20401618984)) (node (lf 14295916693) (lf 8264925063722461151272) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 135803645722704) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822230220957885309060) (lf 131954482855966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 131953073455150) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 1144009971320029230) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 7674737322161552801800) (lf 3326221) (lf 3326221))) (node (node (lf 10551816850382935736334) (lf 1008901983371526190) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819325087) (lf 8486340027006813945880) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219142) (lf 1135043461646352504) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 999877189984567310) (lf 3178821) (lf 3178821))) (node (node (lf 6641602578041397330052) (lf 1135012668542779456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 9150422815860589019164) (lf 1925325) (lf 1925325)) (node (lf 16175169744) (lf 882803944261713956) (lf 16175169744) (lf 16175169744)) (node (lf 3252619) (lf 882790196742488090) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 891797395997245466) (lf 548869)) (node (lf 8412526040113757855876) (lf 117660831105096) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 8265006121918684200988) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 1112503468176310308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 891820486949388356) (lf 9740205152082650513412)) (node (lf 417811) (lf 1117019164512288870) (lf 417811) (lf 417811)) (node (lf 134704470204565) (lf 8412553059507934543912) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816699) (lf 135804585099358) (lf 17114816699) (lf 17114816699))) (node (node (lf 5838675991) (lf 1144001176099864606) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 131953476108340) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 9298185929530488422446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326223) (lf 8191291192222633558024) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 131954482987054) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 9298113859841822457880) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15503777959) (lf 16576790579) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 6051225691885624573972) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 85771571781660) (lf 846766897281597476) (lf 1597575)) (node (lf 2751766537) (lf 1026937276360065108) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 1080987066340999196) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 1062952873400696883) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 711654512359882780) (lf 999907976310145094) (lf 1171471)) (node (lf 134702859460773) (lf 702645114417414168) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150809) (lf 9298275998224501112872) (lf 14430150809) (lf 14430150809)) (node (lf 1139548161054703804) (lf 8190993954647226564616) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 1026927928699289640) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 131955623592020) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838175) (lf 1026922976333332538) (lf 8657838175) (lf 8657838175)) (node (lf 3490079) (lf 8191020979543525720078) (lf 3490079) (lf 3490079))) (node (node (lf 12953313433) (lf 1035935128759353396) (lf 12953313433) (lf 12953313433)) (node (lf 1728707) (lf 7895918118056491204636) (lf 1728707) (lf 1728707)) (node (lf 136355549855912) (lf 1112503466297262088) (lf 136355549855912) (lf 136355549855912)) (node (lf 3391829) (lf 738671711339446292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 105562781081664) (lf 936838891037130788) (lf 2483200005)) (node (lf 163834346553378) (lf 1117010364661170262) (lf 163834346553378) (lf 163834346553378)) (node (lf 184723389923400) (lf 810742501530304542) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980549813) (lf 135802840268868) (lf 16980549813) (lf 16980549813))) (node (node (lf 114358941237384) (lf 1008913529384468508) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564839) (lf 1134992877669023772) (lf 1564839) (lf 1564839)) (node (lf 745555) (lf 1116991675178090548) (lf 745555) (lf 745555)) (node (lf 70927023841377) (lf 7231817306008113594376) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10404369013426501156891) (lf 107215270019136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557073053) (lf 138554572406908) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918533) (lf 9298167925027583557696) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309873) (lf 8191093037137563779086) (lf 3309873) (lf 3309873))) (node (node (lf 1008893188419813520) (lf 1026922978950807610) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 98530627489893313900199942) (lf 954857689472204828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 200119438647402) (lf 999877190588547086) (lf 200119438647402) (lf 200119438647402)) (node (lf 3514795) (lf 891794098670321684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 16107724944) (lf 891816087694917692) (lf 4764852231)) (node (lf 7449468943) (lf 1135030259721961539) (lf 7449468943) (lf 7449468943)) (node (lf 14698586323) (lf 8265105202209998159902) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1062963868517138483) (lf 2040053) (lf 2040053))) (node (node (lf 83418980840614172431630340) (lf 864777999202385950) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639513) (lf 126455381098598) (lf 8120639513) (lf 8120639513)) (node (lf 6510256157) (lf 139654084264062) (lf 6510256157) (lf 6510256157)) (node (lf 3514795) (lf 7674692286165279014920) (lf 3514795) (lf 3514795))) (node (node (lf 4093878293) (lf 139649520590974) (lf 4093878293) (lf 4093878293)) (node (lf 4228341807) (lf 8264898033328603856920) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 9150612004428334268512) (lf 15906676901) (lf 15906676901)) (node (lf 3440955) (lf 882783600880680974) (lf 3440955) (lf 3440955))) (node (node (lf 10773132748219717271556) (lf 963877535526600768) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1477224663142137864) (lf 6862999529118679597084) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9298240007368015970476) (lf 98416223698964) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162479) (lf 738675009874329626) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 936833392271032346) (lf 286739)) (node (lf 6912598055) (lf 126456924258376) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 9371810766343270563868) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 98417297588260) (lf 2007251) (lf 2007251))) (node (node (lf 6198790635083801870468) (lf 1008913529116033048) (lf 936856483223175236) (lf 6198790635083801870468)) (node (lf 1466515) (lf 136355549110392) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 1080969474959999016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 129754385465452) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 783718703467708456) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1135009370343440442) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 8264979113515059462196) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424537) (lf 8707863076682223829000) (lf 3424537) (lf 3424537))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 8657575993) (lf 1080987066072563736) (lf 8657575993) (lf 8657575993)) (node (lf 15504023721) (lf 806229004821676040) (lf 15504023721) (lf 15504023721)) (node (lf 3424585) (lf 7674539170375017906196) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 107212988088350) (lf 8191237164420267802660) (lf 1335443)) (node (lf 11342766245) (lf 1117009265149542484) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 9150611967044938924060) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 103361475477555) (lf 8389566565) (lf 8389566565))) (node (node (lf 1216014783430770703) (lf 107213927710748) (lf 108860241985606) (lf 1216014783430770703)) (node (lf 9002839869819446395028) (lf 1008889889079164952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950549) (lf 837765199745728558) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 5682263782215928414216) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1116985075893731368) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126696718364) (lf 1144031962760986710) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101321425) (lf 9150593969139103825978) (lf 15101321425) (lf 15101321425)) (node (lf 3375401) (lf 6051225688587089690638) (lf 3375401) (lf 3375401))) (node (node (lf 15101075615) (lf 1116999922052169780) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565910847266882) (lf 9150296715071022415900) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315742819) (lf 98415418392584) (lf 7315742819) (lf 7315742819)) (node (lf 3490135) (lf 8191201126827155750932) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 116557897359444) (lf 1062939679395774500) (lf 11074084997)) (node (lf 15839232173) (lf 1144031962425442390) (lf 15839232173) (lf 15839232173)) (node (lf 132505178579089) (lf 131952939352094) (lf 132505178579089) (lf 132505178579089)) (node (lf 991351) (lf 1112503470458011718) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 131951864864796) (lf 10134659219) (lf 10134659219)) (node (lf 2023591) (lf 1134993977180651550) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 1008911881190768704) (lf 14967070931) (lf 14967070931)) (node (lf 70927023611969) (lf 693629116787933192) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043492070650799079562) (lf 123156846174304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905971885) (lf 774704908015468568) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 1144046259633373248) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424565) (lf 7231970431693979353102) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880117485712) (lf 131954483085370) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1035945575865442498) (lf 1144008873822109724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507057873069) (lf 98415821193230) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457381) (lf 936830094944108564) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13355786375) (lf 138551552508028) (lf 936852083968704572) (lf 13355786375)) (node (lf 12752117902) (lf 1035953267949748324) (lf 12752117902) (lf 12752117902)) (node (lf 8043744303020015894674) (lf 783720904437121064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 114356591919155) (lf 8389615723) (lf 8389615723))) (node (node (lf 117110136316053) (lf 963877533244899358) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 139649520631934) (lf 16711622837) (lf 16711622837)) (node (lf 1567305452923551772) (lf 7822230230848925761582) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 3227913) (lf 846751505326768136) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 878304193596047406) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 7084333434206809341976) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079493) (lf 9298276029010826690656) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326269) (lf 891790798927478798) (lf 3326269) (lf 3326269))) (node (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 745539) (lf 9150395794262824747036) (lf 745539) (lf 745539)) (node (lf 69826438291503) (lf 891811142845382682) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309935) (lf 8707709964190497603610) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 999883788262293530) (lf 1106053)) (node (lf 11745419427) (lf 136352529055816) (lf 11745419427) (lf 11745419427)) (node (lf 15906513101) (lf 8265096193911231774748) (lf 15906513101) (lf 15906513101)) (node (lf 2056419) (lf 936852081955274803) (lf 2056419) (lf 2056419))) (node (node (lf 756688309946753158) (lf 131951597019160) (lf 1062957271581818948) (lf 756688309946753158)) (node (lf 93091568025198314593337380) (lf 139654083993726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 9298113868637915480104) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492541) (lf 12013535342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428896601853558792) (lf 864783496760524840) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 1135012668878323776) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 1080969475765305396) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162395) (lf 1062924287440945160) (lf 3162395) (lf 3162395))) (node (node (lf 122606218043535) (lf 878307492533633076) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 1135039057694261272) (lf 106115624304824) (lf 106115624304824)) (node (lf 16712081637) (lf 882803942382665736) (lf 16712081637) (lf 16712081637)) (node (lf 3195211) (lf 693635715065659412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 11543904323) (lf 7674737337554715590692) (lf 1089541)) (node (lf 11342749833) (lf 1144030862913814612) (lf 11342749833) (lf 11342749833)) (node (lf 14027448463) (lf 1135039057962696732) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 1112497972765573188) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600770206283894702214) (lf 878300893853155356) (lf 1062963868651585616) (lf 7600770206283894702214)) (node (lf 1515699) (lf 783712106733486108) (lf 1515699) (lf 1515699)) (node (lf 136354475983060) (lf 1026916384095633454) (lf 136354475983060) (lf 136354475983060)) (node (lf 115457138711704186634747966) (lf 7305577260705321746440) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416393365) (lf 1144006673658003496) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 1117015862554853472) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 9298194943326812946490) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 7674539167076483022862) (lf 3522857) (lf 3522857))) (node (node (lf 12953297041) (lf 1144021519816441908) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276964839618) (lf 7084306414808068325404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8255299691) (lf 135798813884424) (lf 8255299691) (lf 8255299691)) (node (lf 3293533) (lf 7674728321559367811092) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13221798021) (lf 123154967126112) (lf 7674728343549600366652) (lf 13221798021)) (node (lf 385063) (lf 1035951068926492768) (lf 385063) (lf 385063)) (node (lf 1080978823360118928) (lf 8264952079822667284510) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2040055) (lf 108859033698355) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1134992877333479452) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 810740301567524904) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1144019870012129344) (lf 16846119067) (lf 16846119067)) (node (lf 70926620958785) (lf 7305649318299359805448) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1286173) (lf 126456924831846) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 8264843990133075312664) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 131956428505160) (lf 15906676963) (lf 15906676963)) (node (lf 3359031) (lf 8707709957593427836942) (lf 3359031) (lf 3359031))) (node (node (lf 811043) (lf 1135014320964337722) (lf 811043) (lf 811043)) (node (lf 8486466157489704943750) (lf 7895990175650529263644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091597) (lf 693635714461679636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457383) (lf 1062930883302752276) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 999902479959965756) (lf 13355901063)) (node (lf 167130062766120) (lf 1117018061242564708) (lf 167130062766120) (lf 167130062766120)) (node (lf 5704818709) (lf 1135001675372658728) (lf 5704818709) (lf 5704818709)) (node (lf 8255266875) (lf 114357799878707) (lf 8255266875) (lf 8255266875))) (node (node (lf 7822230220957885309074) (lf 1026927928028200990) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1008901983707070510) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 9150422825756193669166) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 107214061240366) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575583) (lf 8264952076524132401176) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 9298276031209849946212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 936826795201265678) (lf 3506497) (lf 3506497))) (node (node (lf 95119098552453) (lf 131954483134528) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695949) (lf 8264979100320919928860) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 84669777731610) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391859) (lf 7674728324857902694426) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3342721) (lf 7231970443788607258660) (lf 1597573)) (node (lf 8486285992611741450374) (lf 139651063988296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 9298113862040845713436) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 999902477677985843) (lf 1859763) (lf 1859763))) (node (node (lf 17985404932) (lf 1134990678310223896) (lf 8707800060372300988486) (lf 17985404932)) (node (lf 103916265447589) (lf 1144050654123114616) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 9371954888128416448552) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 6936615357632695353352) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1261038683667218440) (lf 954870334661230632) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860085) (lf 16107307080) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 9298167918430513791028) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326235) (lf 6936642382528994508814) (lf 3326235) (lf 3326235))) (node (node (lf 10671595665) (lf 963869285632622644) (lf 10671595665) (lf 10671595665)) (node (lf 680003) (lf 6420178592157042720796) (lf 680003) (lf 680003)) (node (lf 136355549855972) (lf 891787500996575240) (lf 136355549855972) (lf 136355549855972)) (node (lf 3178833) (lf 7674584206371291693076) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 107214061830190) (lf 891802894763343908) (lf 4630585349)) (node (lf 7181131811) (lf 1026938372113596502) (lf 7181131811) (lf 7181131811)) (node (lf 999913480378695822) (lf 9372080982320913285148) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16712114389) (lf 1062957276212330564) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956873) (lf 107212853280796) (lf 1062971566440939614) (lf 9731956873)) (node (lf 2023609) (lf 1008892088102420508) (lf 2023609) (lf 2023609)) (node (lf 136354475983000) (lf 1144009974407479342) (lf 136354475983000) (lf 136354475983000)) (node (lf 140204511772862) (lf 666607519023661064) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1269787) (lf 98967590363188) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 131956697333860) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 1144019866924679232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326251) (lf 693632416530776078) (lf 3326251) (lf 3326251))) (node (node (lf 15100747921) (lf 954870335869190202) (lf 15100747921) (lf 15100747921)) (node (lf 8412670172895966150788) (lf 9150341751067296202780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1112497969141694478) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 882786899415564308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 126453502009446) (lf 882808889648119868) (lf 2617319431)) (node (lf 7449468967) (lf 131956429316192) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8486340030305348829214) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 108863664685126) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 878294296917508126) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 95669055520814) (lf 4362543129) (lf 4362543129)) (node (lf 6510305309) (lf 131956831780966) (lf 6510305309) (lf 6510305309)) (node (lf 3227907) (lf 738665113061720072) (lf 3227907) (lf 3227907))) (node (node (lf 237595) (lf 136350985707640) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 774706007527112728) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 1144052852273938504) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506487) (lf 7674728318260832927758) (lf 3506487) (lf 3506487))) (node (node (lf 29139809902627) (lf 107215269199936) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120437257) (lf 1080959578549895196) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 936847138716516372) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244397) (lf 7231862351899992031258) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134925950981) (lf 783709907374686232) (lf 7674737355146901635140) (lf 40134925950981)) (node (lf 1466419) (lf 1144039659006836836) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9297942731852075089960) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 1062971569863491678) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 1116979578335592478) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 1116988374764159022) (lf 4094124059) (lf 4094124059)) (node (lf 53332689936415) (lf 8412670156396781273134) (lf 53332689936415) (lf 53332689936415)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 9297996766251510611992) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 1144050660901109880) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 999877191192526862) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113757855906) (lf 1135014321366990912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 9297996768450533867548) (lf 1679499) (lf 1679499)) (node (lf 1007733) (lf 1112496871106445348) (lf 1007733) (lf 1007733)) (node (lf 3375481) (lf 882790197950447642) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p34785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c4d889d506820c2a50cc0811431066e08381031496066c48151a1a33a467e1bc826ea33b0a5436b86cb0cbe45cc4a289f51402176433d86ab0d4a0d4c32284bb033607228cdca010dae29aa401c805100546661c284950a3128ee08381031476066c4785197a32a29ac3628a64a32b1b443658aa2a327296c3688a92a323231436588daa31f02740af8f8684df19641374fdd82be3f728bdc34b06a645ea8c6c11f231724fc40451898d961b344f45169813a0a2c8b44f99813a3e640ac8fdca30f2a5c8c18966a30b0a2417482aca307176412751818ba61a9a8bfc65906f21afa8bec345069e45ee4a286d7129d45e649186d1126526c64d086d1136145de332829722eb45744005173a2e6299436989e8a2e71b4436b89fca2e3253c3688962a29b19648a6419b870a066a7c4c15f1f1145be32386a8a2db19ec354516b837221a23bcc6e90ef1453e8a7811e8e1f2014387516986e60c2a0cdc09d013604340cd516785d21934144802b00320d1415586ad0ba6176410047d78fe61f5a8b2d15f0235458e385811a8feb1bac3fa8606a2c344b4385515f8e1a4576409874ca2b71a1c36051598dd61d5c15a5157902e1f4a8aac11b22a70ad4874870aa29f1c3c4028774a29b0de433d90cd0d81452e0e18830a28b057c7ca47118e661fcc388513b869220d252bc02100320252504ca3b14ae0f0c50450cd881e101c0d385189537192c1574989813a026c74c8ebb02f23aba4bac021003244f24b8c3d91b3924fe37387128337144c0cd473185161cc2497c28b0cb21a1c311490f8582188a456c95303ca24fa43fc28905550abe14482ae852b44bc89d840f080e451414a887f125e2854434808108a2226c53081bd034a06c44fc911911a61b5432c8a9b0cf61af428c84a709ce28ba43fc5fb080e0ffc2cb88ad08aa25c44c48975121e26344be80810daa21fa4c4c02b003226241018201049e0d048a5827513ba020486684b3229d26261268989044e242a4b8c971049a242c1138989127525c60158019040608041a7824e90ff25c40de887e915b114442584b508a222b48a651518cf61a928a5c933122e1b5449150cd911a227c36a8884915b02044114295a28a17ec015801922960a5433485970cce22b4127824d04060d041a7834d054a433448b89330daa248c8a6c451106143360108019219a4534049809508a212cc13a914f93fa27a427289e0a29b008420383d3229a09d44ee89f10786279425284ad229e09d44f0514f87fe006401683bb04ea27744f688b9110a0eb406e8eb4a19b25c44c686d512fa114441d48ad9276242c00c802b040209d44a2883512a611444a7898903ca24fc14482ab068a0d0c4b184e91159262604d825904b63d2a39ac13501290a568a591450bf611044978a85142a16944c4820b052a257a398c68721990a56127824d062a07740fd89ad05020b5c11587310e6a1b94373874d0f220a5c14a83e50c6618e41e18a9b145e291c1a984a711a6036c44d514ba28a17ec2c8858b12be452c530845110d1452e0158019049e09341018341069e27e436a8a9aa28f09341a08202a28b026c0108019228a164443480c7228202528a2d14b0136008400c9145228e101c1ff809b005a008400c808f107621a442f85970776216c1e9884b229a0f0c42984a5109e0eb412c8ea0a29b026c12c8ea2a28b101c1ff802d004200648a088690b2e12b425983bb07a645128a5c40707fe026c0168021003201f40638869106220ec2cb85910776216c42f83d31096020441184ad0966214c42783c3075a09647ae51498102212a8a3c095018d4516049884b10b6217c429884f075a450e1e18ef0a283026c89fc13b018d44ee0108019227644f609d8094a277101c1ff809b10c6031c89cc53508a544de3e988170e1544d60638862a2671b3c4fa51318b66171a897c09b04d944b640b87a884df19ec35f426d84da0b1c137512b83b2087a894c1870306054c145830d0c260b42356c6ad0c161aaa188c28b0d020c42893c28b0615449615a90e90ee5448e6a58d7d0d9235fa890c1691ea9447e24d83d08fbf1f7c3c0c7fd0f014476163839689271954249511b900a1d6a1e9c3a507a5446654f8a610d9e27e288bc2f105ee073205cc09b01714456299851ea227010c888c0a1221f09e4886c6f5101e1d0a885c09b016e02e40498091021a0e0417b90cea213203439c46e181421bdc37087810765441e051910589e2440e37c91018fda1ed239ec39b0a92012c1d946e38dc61cf23c1c7830e5b1efc39650ff88ee13ca87ec4cf0c451cee407873aa1f7019c87cc263015943de05690d9a1b21cea395c0430e56028287ac5fb0bc943ce025822707b6018404350f18b72096c12147ab891e181c3d590ef90261fda3c3c80d0f0d43b62d985c4a1d70ad43a590e9902e1d5a873c739101a1bca872c067015943461c2867b21a1438e05690e187da090a86fc6f30dff203437f412982520b4286ec80d0e2d436e38c90d9901e1c0286bc7e30f7e1bea395c1eb0dee1ff439550d5886e02e222ec3fd080a115222dc45b07ee11723e2c7c70f89434e230848ea1a3196428686c0a19f196c10a82d0a19b0dfc189430f86fe1a1c18750cb8cb2432610d8588a18f14dc2a750c58a6e15fa0f7c1ef03ee00d2330c64f0cc13386327865319c1) (ReplayFast.packedGroup 6 0x4ec26048db85e22512456c0ed03360a6445681b3098122b614c809d062223fc45686ac85330a6488c40ed8336027401580210032191446d86a90d5a05cc33d80ed132a242c14c82f1036e26842e985d9040a0e5c16380910475268652d86cb152d26560cd8411080e0ffc2ce859b08a617944bec97d0495262652d9133152d25f604d82372269242e54785d912bd236e322809d0622242c8b688da928b0de41cb48db8336103c2038029003225f488c84b3094a03cc28b859d0b2a236c4a28a5a92fb066c2078407005a008449188ff096612941e885170b3a165446d894513862684462888d14120c7406d8faa91b7101c010802d07a227644da88db149e28744518a8b063a036c1e18faa928b225c52189a9119a273406d84fb063a3eba47fc2f1081e101c04e8a6113a226b44698a9f063a0e5c1bb88ff0a3a14040a08fec924700a400c891d826203ca485c6450d521ab433d88ad915a1b2c8c348d793421b5c4ca48ad94b617644a742958c9e18ac869866512ea1ea210fc5d30d49066e485819b043e248c14a89e88ad70ad4874872e852b09d4897897c843f0a5436b819b1216087c14c89f50cf600ac00c89450bb2093c12686a522fa15ac101487182fe0ad488d8724853346248cd419b8336087c0de913b033606cc10f890b052a0a648c883790cf627f43544299833606f410f890b052a0a648a6874d90ae1b2c4384299833606f410f81311336242c25386ad0e9a0a64431474d9246139c48e4299805600642e985d9040622b47cc8167231d087e485819b052a193c8b991792326465c17982e50cb20de450088d7143204ac09881bd13fa087c16882890c4226c4244862d0cca2004372874d05321aac8b8421f92160a548c99197033645cc1798379034e27f40de81311402235c897865922f20b94327840f080e00ac010821f0d86146425389890b16199440086e50e9a28cc4d8839705330a0418a829901c2213a519c02b003246141578341040128661bc8659143243343614a1987fe00b400c84a70771235e46286d111ad280614a890b22e606cc0cd49fd8cb2182c35f49898c4e18ac519475586fe2622374c6e90ea926361408298926f0f6c1ef85351f81242e0cd82950a6207040df898d108e1b344368870913f0f0c248486d8cb219ec35e4831946e1b344f0419b852a066c4858831113e1b3436289fd038621b248bc09d02be3aba44fc89f05ce193c49b8aa30da6189c5008917094628745278081020e463433249d58dce1c4c08f4917837628dc55184eb11b522e68c5811c913f227c36288a29063066c45c8933033622e40dd82950c9e0b9c418899b038606bc420862d104e20b4471c0db02062a4c08d4831833622e40dd8029003203cc47188b9033600a400c81bb038603d48b38a11010220c2471c29505ce22e40cd8917037606bc090811f01b2040c4cd88a701b6238a48bc29505ce193c38986e71012245c4cfc62b0cc9266e144834505d2191c1564917833622e40d7890b052a245c51587130dce202438586eb0f520b9c32784a311da19943018a971486275447d49178e261b9c404870b0dd61ea4173864f122e19940d781bb0c9e00a400c86030c4a18b44cf80f513360d148c2499f8946459c47688e3133e2756282848e922f28dc4ea91670c5a26d245cc90b03360a5432788b90d9a0b8454b89371146245c51b84a3143a293c040810714ca047a48bc2e10c56245c4ea8121023e037408188db0346241a4eac64f1525245e29a809b00fa031c43848b994d6066c14a8885122e27544f088b9143218ac173864f21d522e604e80dd149605cc45c50eb82422a4e38986e710121992525c0dd01be292a4eac9f505ce193c25189dd13ca020408389d5023d29ae0cd82950c9e03645358885122e0b9c4fa8a93094627744f28081020e04744eac70b0e261bac37387a9101219943018629092227b41e189d4952700a400c80f50372211a535c19b12160a5401480190d9a0b8454b8937114629ac07a81b910e129ae06c864f094628745278081020e0474532c70b0e261bac37387a9101219943018629092229fc1e1858b1515242e0cd8a3b1215292e45c8351132928ee33d86590a621af24bac8170ffd242e485829512ea2a4c36989f4943302044ee49d58b1627c24bac29512ea263643686d3108d1cce3f9873292eb066c04d845112ea031a485c19b1216070c41a4989813a258e14586870625242e0cd890b1267070c411490b9216066c1a083472296006401480f3004214c40e181af011e209c420882d01b645244c4490b86f2066c485892b85d20e5a476c107020623b2485c7570d571aac12747578386218a355c02b00321754101824a83370a5401580190336248c446894f05ca1d5c51d86ab22e6464c1bc912f12fa082c485824f04960e5c2ea82e90405242e532862722e6193c18a8341068e0ccc4d888c513860a0406d836721d60a62355c94f0eae2234491802b0052006433d8a5b0bb21aac352917d22f6190c4d088c501e6080c52980db03ca463a3abd19714d646243ab8a5a83370a5436886cb233a242c0cd919512ce0d248c3490b9266242c49587578692460a0cdd19d06f20a54368864f013a0b948d08963113e44bc4c6820b03362864525811f0e161bac3ab82b506ce275414583330615292e04e827f0502)) (q (ReplayFast.packedGroup 6 0x14ac7c2852321820fec1fb88fa9387107c211852b215d26e601c80868e371fb438d49b581461bcc406871713630bfc0a349ad80a202524d4c06f07a5267e10d826a932b24cc0504975890603d24acc69d02d225262e38945a1ae028a49bc28f051a00d2499d0d70b8d245e11381e6920f1efc3a348fb8936064428c46e7808a1b9a476c8e704620b42473c23902660252471c18b031e0b42469c20d2189233602080a521ae1712451c7bf0fc5147e02b83bc8a37147c201851a913f10142068518913719641bf915a8d831964360489780a20ef2075c28901d60bb41564885813a0c2e145830a90f704c40e44869895e0722431c131039d1e763ce83f490bf1d3c3d04853808a213e050884b888a211e37e87710f490c2e1be830a90830bd44a246ef8ffa1bba40ac975102920c62e38701105b203c3ee48278b3a12fa181c28302820c0a411c283060520863b987d3902e20523d3c4cd02f205123bfc0cb02891d8e37280a08eaf1c043a7c80f0efd1c4e0a286eba1ba1bca373c09f07621b9637e87710f091b76380880f0dea11e60af809e88bf04d40484311900a1d3a155c0df131905ee40b876281db066c076817b0b3a0aac2988311142a2774366886d14390c460e1884a85570aac0cd817b0b3a03b42cc8311145e29dc1d6801907fe00b41dc916b11a626b40b2809d0823057c7c5431182f603b418882e705c2104444286dd108d10460e089328623193c15580ed0052006418884ab0dd610440dd80f51336070c0d7884f108220b4413862b11c510463758311055605ec076819b080e0084298841113c21d5c315865d0c9e16644f683ad0cca200440486e50dce1e9c3e687130b2627c429b854d0b7e1ab4525811b08f203fc22f84a0882303b429a82ab02f6066c3668a3b1062104440086e50f9a1f4c2cc8a7e8fa718ac1d68593151614dc2a687a98b7e17f23abc59307a51bae0768311095624cc44286cd1146142c43646dd88a24502188c19b055605ec2ce84bd01da0704155819b02f6167425e864f01da0c444f289e10c56164c4f886650786202437387af132a06a447343118556066c0bd859d097a03b436686dd0ffe1bac1888a3b0352241a36ec64f082219ec33286250c5218ac35285d314491046327899f146d0c463d4859d097a193c2c981bf109e214c42f83c313290aae0cd817b0b3a03b432284b10946166415581c30622221444d86cd114619ec35285d910f50c46076819b02f6167432284b10946166415581c30622277450a86cd143a19ec35285d912910c46076819b02f6167432284b1094614d42cc82ab035a23b404d80c700fa070c2988311148e27e453b865505be047c38586eb0f521f4c2c98a85078614dc2be84930d6621b454f431185ce047c38587130dd61b9c3d488090c9e164c33286030c5229bc44f8a3e85570ffc00c802d077621a442588531046216c32782e7020e18a433287ff10121bac37387a90e26046c06c848908be12441e1859310bd05ee076875713ea05ec2578a8f0d9a28ec54b417b945603b43ab89f5013a05ec1558173034606d418a835111f6225c4d482df020618e406f8298855705ec0cd80ed08220ffc0148019036a05c407c86ad05120bac32382ab03ea07e42f2417b919a02744d6817b139a0c4419e895882f703b40b285350a621d5c4fa83610632245c44b82df02f6050447d81ad10c505ee14188210a46027404d8f911f1e3c6c21084c50892218c3cf81ad0dba23ec3ca817b07ea046c33b871306061b9c3b4491782ca101c1ff809d005a008400c84ab035204ec1dc83d1142223ec48b8141126e3e2a4d6c029003204c407a494f86ea253a4d0c5570c4526560848461092126268ba898c92fb0d4c2f249678cb2142c36082c90941243e31b890b81b60a668b2898c81db0a64076898903360a6407689950cae18ec2ca802d082200ac2cd897c81db03b41a4829912b123fe09d809091af0a04438483585060da40a0883490e318b448748358c9e0b9c08188708e9b126c28c421f8c86087a14cc19b0b3a03b43a6864509820a641a481bd10690a660cd859d0e9a191414c86090c8e03b4312860b0d7e130418a829911fe0dfc4b38283058e0bdc11d890b03ba235c5308a2f09ce234a46bc8d7121f193c16d91768e9b00b4208802b033616642c9853f0b3a1d3415f82f1121e0a623a6c19b0b3a268432c865d053212fc0de874c93430084203819b0b260f4c2cc859d01da103c0158019134226b414c8349040a26c411d82cd0e9a06f40d584c1097e147423284a08e9b1d3443449b187fe166400c802d077616741a58029003204ec07984c1097e119424449ad805a1044015819b0b32164c4bec53f121f19ec35f897d121d268601684110056066c2cc85930a7e16740768289068a0a6433d862312fb19ec207840710da466435f494f842609ca076c19b12fa1674076864722da253a4b3c9d113721b5c4e1494f81da066c14482eb0c8e0aac0fa894e92bf1864354494f92ce257c365894e92fb066c076828905d6191c15581f903ea10441ff85e50d5903b60cd840707fe03b42ce845312fa2562076c19b01da26541788a8f128a26824caca5b151e1b5c4fa48ad8c864602076c19b01da23fc0158019115a0b1c8c182b90476166410248ad84de22b2485c1b110d2215c36b884691ff) (ReplayFast.packedGroup 6 0x5236dc6db0029432621590e4912f0e8c44b451f8746147a0a8c09d02a1053604e814c82a702740a94155813a05521ebc3a507ad0f3e1d283ce816b026c05a40bd813602f235ec6590d790c4e14583128d7f196435f414f813a053a237c3a708dd0ee61d183b88d87196436142ad85120ab2530c65b2191162632d858887ab0e941ea43d1874a0f4229fc3a90a7d0ede1d183b6877f0e8c1df43bd87460ef21ddc3a3077502ee04d80ba816f026c05b47ed81364352250c65d09411fae21b8a608f7b1fac3f687bc8e2705640658713014946560379193825a46460268090a31f0b4409782a301e546363a786eca31310e43a647ef8f7e1fba2b4c5590ad2188a8c3c6b30bed46160298200a30301142a486e0a2fb1bb438080850156044c0ba81c6a2f701ac03682d0a2f316b42fb51778fbe17128b9c47122d945ae1ec804522d6111a8b8c03922e11bc63b886f0a2e345ac8b3516d8916044c25c516b8f421bd404f516787ba111a04cc5290891025e04b80170131456e34e84f0a29b01844dc50ef856a181c8778758840f08d416841ff840e00740ff4f31801e0522523ca47084e10a485949b184720b4238ec6e30e391f8e14980e88ec30ad43bd87608e33203c38c47b58b52169c29d85888e8f013c11b8206811726c421587b50e8e109c7aa87e302ae057c0b28f3101163c7a3f1c9b108561ed43a38f5707da028c37d87bf0fc6171c34a8f5a8e8f1ed44d88429084e1d1c83a51358dda1bd640786f48e8f1ed43a389b1083a0644530842920f23bb489a8a10a29714bc22951498746015c1dd513b8d2a417a89ac69520f927d604e89f48f6b05a43da430f85160c3a4e6c9eb14061b2c4fd47b5936210ac2148747139a1ed288cc04501491ed67c083ed07d61a742e387e10fc61fb43df87b50df613cc0528471006e01144a48f64939b05a43a389b1139a4462899c6850d81446621384292231446e886827ca2330fb41f590bd0d3a171c3f087e30fda1efc3da86fb09e611c40528037008a25248494ca7994e32743658caaa20f0e0c13550eb87f611524e6c09b083a1d1c06181910176095453089b1085227348618f15071a43a601c80a1219b443413d49cd883a1d1c04d80c3032202dc0388073017614cc1f683eb0d3a171c3f087ed0f6a13cc23884550a660fec4e6851d07061afc30d82d1027a19a426050058d5a093c672500380d201340474fab921a251c13a893c962b2c6458886cb162925261d1841507711d1e4d8841f0e8e25248364aa38ada080a4a4c41f083a10ac7a9842720d606444fc8ee7154628423a3c169136210ac20f874712923dd254fc13b039925261f689491ef126d634e85c68e8f26c4213841f0e8e05d40c88185201605741f589b48e8f05a43a347498ee21d22504c1cb038e0bcc1cb4747883a27e44d8841f0e8e3c2420e89f907da3c344a4c69712911d1e4d88fab083e026c20e900301461bec3df87470eda09ec13e82550442089c05e9043002e009454f8a08a0071a745084fab883a27e44d8841f07da3eac4ac8f089f5726c420f838d1f56284485c4fab883e1a7485c4f998df61efc3f18f918b8e2a8e34a90708fef1fdc3034a9f8d3242e254bc149001e091a542c02504011c9e3e38726936326c454290650d2a41a2549c4ef151f1ecc3d047dd8fba203c3d0408b813a06244fa4089811600040444a8593621a6454290ac9517044c0e64a858d3a26c23c7c8050f1d29be07487098ffa1c22535c0cb02911eb640287ac94cb084c135430d85160c32530c09b00d2030405b4a4f874601441dd4a47943a4284216909c943b108c21090a693e31bec3df874704b609ea4d8c9f1136228747a84a4384b202a250ec43120cd2856018841293cb044c07a49b1943a26c44f88a43018a27944078743142a09ec12c8a46942b26c452180c51429292e45481ab1175291e7b68a111d45290e1f68959213d28fe340830c94770ea43114a378a4e13c2519c29103d91c5e1f587db0fc620343df87170df6051400180a494570a8c07c4a25a2121f6a3bfc3eb0efd27c64d889f120ca418450889d901863b9401b804100d2117c7d549f1936227c4512841d145605744fc8185200128be1c4827a9457427c5088efc93e30fb41f589f102ea06144a285c7136a40124f8c41d13e227e450ac38d142a3c12512c0c3143b093c3568aec9403095412149f187da25142e38a0093d311c4279476b8fda1daa37ec7710df926c61f6842513e227a47b68f510b8e1f6c4068717084a10847b581891e6a058421284211ed6062479a817507d626c24f4c9f102ea10840c8818520c627a480187db101a1c5c1f582ff02c2051a50cc74304f51ce639c880d0e811ece40787b293e310944f88f7113e210744fc8f0513e2285650890ac93e30fb44f88425142a25647a84a1587da27c420e8a1513f2256477249f9813627e250ac9f1142300e44ec49f18a5627c2500c09b20ca1074500880f0e8609ec13e8255044202f400b802500d23c0401c8227014240ec37d87bf0eda05a4504c32f0522093c0fe4a01813610744f289f980d202fc05b49f581a2134c0a749f1a0ca0fac0b4910693d30fb42e390a493cb1bd43ee83ed0b8e3c044f0c0390141277648387a293b30fb44ca49cd87f60fdc32e86590a2d270e0ac877e91f7270c2108423084a))) (q (q (ReplayFast.packedGroup 6 0x1e1437e89e0a4530e7490f8fad085203447f5815f0996027c912d2250de5489e0c28560a44b16e43ae5223a1e6488689a89e0a43f059423b86e6a43b1c0490dc6f513c148664f092178de6485637f91a0a42301bc47f520f87460eec1dc84130aba15bc23384d10c45482e23b80e4a323437c86441d783ae482c7a98069017e483c8698175033a06440c2906b1fd6133438991911f59483e9058f5302ae41849079057008a029437d86fd0dc641bc1ce81d7017e01a42dc84290f3a484412a824303a64084909c04f11fd48460eb80bf00d2385c05a843d030a41ac2668feaa41f075c028920b1ea6483605f806911fd482e0eb8157028e41bc12c85b908624824810920b20ae01140528a478df61bcc37186ff148d482e20c8573149d482602181d3014a481e87390f0a40b1594527520382ae47fa900c477076147fe50e87010dea028a8e9c6db23f91a7e27984ef0a4e1a7a8b8d1d30159431621e90c520d60fcc8b884eea3fb1bcc05251fb947e1bca8fcd1e5076d47de20c824b23d7015c8f551ed8072468470dd0df0149385e05c819f0179075e77391ed20ae385c0eb8f529343158c4d041d783ae418403a81570072029437e906f0b72386a8fac3830d7d386e1d2839b0ff641ac2168f989c2f3b9c0ab8039014a1bcc37f8679a34241ba0ebc1570072029437b87810dde1bec37186fd0736051c2df8e171c360f6c87983b1076641bc31a85b90852096c878879d048a075c23186790f2f153c3e78796a3e743848ce51f187ee10142f247d78fae1d6a8f6cee70072055c8f6902103a6029437d86e321e241ba8f7c0b700e20b421dfc483077d47b602b8147083247ae2b983baa34310c48d051e9887a14728f3c5bd0b76479623d84810c45478e26284ee825304e409451e18f0a477e37e809ea3bb159c10051db80a2476624183b8a3af191435451d5846e023a521c049148502c605891d3a1b2090a8e8c22104f119263248488a39f1a542e551cd8b8213ca8e5c1d3048547261c481c8a38f045404151c580de00d28ddc6950b8d46c625383d0a31b126c1e74a8b87122a2a8b8c52720e1459e12c91670e0202b28b3c73b0b6609643ca8013048544962d98794a1ef46341d9506d84b243dc8b34f91822603925e2c3db07612d3e3ae87da940328041214a438b8a1f7c8de4a018e7e1e7238bc7e70fa915860b591aa860314c428c425784ce090a0a3d06d14863d4c7c883eb07da10742b08175032206148358feb084e057c38b90610b8e01d434a80a3030a3fac0ba86fb0de61b8c86e8145028e003c0668a01049e06147f58e171c3602e40cf81a50356090c1808b4f178a095c16f91249f23290c7a98f9102ea06147f5815f22e246b637980a2a2e3057c83685b323613e465218f5320da46ec4f08ee713f241bc2d690c50fb63e42862c43d087641ac83084c521893e66262879c948741b48b883eb085e41ac7cc817503123fac0af80a30de61bfc86e81450012290a7ccc42f20d63e64051815723593e661f68f98a2e3386470e856122e247044f08fad1dce013405080a3008a010c0ab815f20ae40847f583a3013a061c0c180d1231e01b48e1c1d9006945c60ba91710de5158670c8e1d2376278477391c11f5a013409680a101460114021815702be415c8108feb01a246ac0a680f507f61a2c26a84870c4615841dd51c182ca010405251bf80aa0efa8cbc16b232d15d62b085750c4544968928390a37b11dc1da51bba0da16cc7cc47798ef2181a8dcc82d0f2a46de27185c6a31f014c8c751b58fde17d28d8d0dd099646c40a251b382be43742658149236300443ae4a6b899629aa8d7c5790d5e17c28d6c15f02ca3fac4fa8faca35703440a751a98072027a8d3c5b30eb946962668712a347016c05551a180b643e20f1c1e30db5467602d80aca337004c3ce5199887601d405e51718dfe45c28cbc0d101e946060508001015945c612c80aea2cf16cc12c8244a2532874830511f846e025288ac68706fe0c32885c263219143960bc87a7001202aa86ac5ad04c617da869c43b00ea02da862c39d0eb9291e056800b048528fe37f8a1d84b24322476c6ff11cf016c469c2590159207602688ec902f0274894481380d2442a370c0450dc11c4e02087129023107c8b8480f883e459a406c39b2301201602688e68ffb194c46947fb8872447a3fcc43522291fde32990c48b03194c2c0457d8ca615f22bfc6530afd0ec61cd83b0876b0e6c1da43af87360eba1d9c39b0765123e32a848e8fe7195486946638c9e198a332c64f0cc9124632a84908d73194435c46b78ca21ada1e6c39d07990f161ce83c487970e741e543c9873a0f2214ec28105390a5e140829685370a0414d43c7873a0f1a3e3c28b147d1dee5238771883e287239bc77b0e6d1ca63bd87288e2b1dec38a4759900a1d623b7c7710edd1cfe3b8873e8e3f1dc438f47078ee21c1a3cac80f0f291ebe3e387ae8f231f1c3c847cf8fe61f3a3f3c8130fed1f3640988108f7f204c3e6476590261d92390c8170e411eee3df881c8edb1efc3b640158ffa00523c5c7fd0f151d76406875c8db7203436d479b901a1f9a3ccc80d0f75181e3fd86068f2f1fe430343f58f320fd23cac79707e91d7e3cd83f48ebb1e541fa42b58ebe0ad23adc75d05691d663ad82b48dbf1d6415a40158dbe) (ReplayFast.packedGroup 6 0xc74438532981de4ca2996c4250159439686e86ff085e4392995c6f50f42111a337c0450cdd042e08580348e371c6c37c80a4a6531934157532780b602a2374c6e90c0d4c963e987c0a647109422352798c5a49e2990c0450ec60ec298fc41f088d4c7601e931b80b6021a98cc05301e54c5e06780f28dc30e6c37053159b9243247295313a2f60252988c6f301414c3e2d684230eb94c3619c8152a61705d428c530982ca4704983d10309dd4c1626584f0a60713142108794a60312941e852ff80ce0f2297ec38104d54bee0488093042604a297cc43708a924ce49980a4a5ef019c1e352f589a6062428c481380a2204a979c4cb13851dbe3b787b8a5e3061405b52ef908e1122099c13325db0a8407952eb80c20f1a974c15f22314b9e04a84ad07a14b9614d915f02394b8e106822a8bc7178c1fe85ea8c07041c16c811b0e161c34896915d091e180c4c652e189a6054210bc035126e085c16852df8206047a33ec67d0cfe104a96ec25b04894b6e1ec8444a5b318b433252d78cea208a96ac075087602e235bc66d0d6d4b4e1c1826ea5a31b241b28390a59f0d8c1c852cd882a293a965c1032593037c08d52c78cf61b02962c433076e0ee42c5801707a54b0e2fd92c1882e114a51bc4c5146d4afe02180a08887149422152bd870a1b0295dc7170afd49162379244a5731d743ed85c6a50f01842629286a56f1ccc3a8526fa4de46aa89bc11b226e1ff295ac40d0bc904ae09e812b05a14ace0af84cb09dd0fd61fa92b1a20213b2957c16b031246aa91fc5eb0bca19f491f52ad933607fa8e9c1d323a54aae21e8191016d1e9638387a4a5531bc43d241eb83a607aa953d0d701414a9642380a0a3d306448f452a38dfe1d02950c2590dfe442487c929f80164a0294ec02301294a6e383879c93eb06544fa52858c964a128dad1b50ebd4a660058086a1ef0f6c01f90f6a4f7096c93d5297890603e294ac5ad169e499a93dc5b30f3a1c7c39f927a8f071e0c0f5523b885248ea87bd0f30a9243da93dd27b02894a4e26884cf0ab94a462d98b4f0b894a3e2688412a51b012c2a483b4a517019c21580aaa513127c1e849e5807e0ec44f28084a50f1324263803f07b60f1c0428107250d279623889e4a50f0ec41d983c7079211d429b87aaa50b07ec43f528384b20902940c5b304851e9e0a987a7029d49fe11b8202902710ec03783d310260f4293ec06f0ff549ee0078242a4f30b6c33152778a92473a93ac2cd04d549ce03a87fb874a1fea938c68706fe1afa937c37d02a5480602492008163099c058526d89ae13542aec55d0ade188a935c7ef0e0949a621685f4a4cf1524932c5ad0b8926c611889b08b9316cc2e4520fa3ce483a931c42d0eb9498617682aca4bf135c1bd830ca4bb0eb44f7525b8bfa16a292bc27518e1493e21e84128d13104c0a986890619491e1dc83bb0ab24792515c56d0a3d04de09b8a2aa3f716e4121512980e201cc168506ba48a104a830c41923b5415e320866910fd408602a8feb883247627d6c02504053d4e029887e8e6b013439a4e1d80f20b4270dc0cb01c9386624a846e947f386c05547cd84ce02ba3d3c37d0f8d19e602d80848cdf491c04f454b808a02821f2c52709d9051e33c813b028d075e37291bc828f19e40eb8e191c3a051c7a98069017e025c11c8231249d051e33c814700de1f348304147828e19e49029057008a19bc11b80a10de6437411c81d707ca01348628031019203447f5815f0f4e41ac51f87fb20c10f960a38679240a415c022866f046e408405086f70f020e6c03e85bf1f5a496c3e69061074a059423b91bd0a960f923e6c679028e481482b869f808a3b9a0f1c1e301d119be33c8147240a415c02280a10de61bfc337804d0d3e0252337c1470cf2481482b804501421bcc37f866f0d3f01bc894466f8cf2051c92b90211f5a496c9029057008a028437b8781073601f42df8095003e059423b91bd0a9647ec1f2d0610df2440437983e50ff61e3483587cd085e131434f875d0cde13ca92dc1470cf2481482b921f8736487a92cc1790e25481620c9204a4af013c8f58259012a415c037804520c2495691990c8a3ab013c8ea5253885e05e405741f1813a034407981f100694946079864d01e9493e47180b5038a49361ba8396a497064421e89f8a4930284923c6e5076549162de923f8b76188a862c0f301ea193443f506f819605643d34ee7a3f6028212bc5b903a6095a33cc1471dce19e48629061074a01d4837923f20ae0e6c3fd906b098a10b4912469f898a1a7a519c471075a28cc07b52438dfa1e72920c4d7235548fe83784190aca47ac1dd902100aa3eb4914c165241143160a390c520ae488c1ed922920dd431604d8e191c3a10642b291eb07760edc810805508e2089c7d691c102ca1bec37986f9120e440486291e7247a130c27984ef04fa1b5483850c5883a4312912d22513c148f61d18419082548ee2dc87948cf33b9c7a9921d0cf125d602a8974a3d710648f5523983b6160c29f5221805e080287cc43121f146161139221229903f68c282ac81ef03f400d80f6a46f089c91ac9e1226a26e2919c70124631bd4050522f830a02f2916c4d50c4548ae8a683b3076214dc106857f0c6a1f543df854ea4530e7401c921f1f5a04c40eb902100a648a407a84710762)) (q (ReplayFast.packedGroup 6 0xffc44888c902e24e347964891813602740af8f3e87ff026c04e93f31e7e4fc44a983ff22d20d1c9f089c687ff05d404d89ed07fe216c063914100fa453c44843ff81364fcc3cb85351d5a00e41ff815710f64f7a1ffc09b27e64fc41ff8019119202940b886f71e5a1e048de83bb1ecd4b3e0b28f96a29f040c16f914f259d4fce12c912f13014fc604e8ff310b64fc40cf815f11914fc604d8f5b013a3fcc12c89812726271c207840711ea05049ea91ff0a621d348345169866645a29f7c6fb01414fb625980f2a7d705ec3a553e98c6626329f3c62d052d4f9617493e38c8e21fa9f0c14111914f7e04e809b1e7e056479653dd862226329c9c09d27254f6e1c186c2a7b31b2435cc66d0d714f5e1bd8312a7ab3d6c0bc90769e63442486e824504820fcc79847a58f4a494a372c04501421b94946538187064b1a375c4cb27021bac05153d38cea1ae29e3d3c7028947ce37986ff0df61b8c8f953d1a2a6047a9e7c0cb01d11dae17782ac865b0cb43b586f8a79b074c0f353c787d602aa9d6c6ef01054e4e1bd912690af216442b8034a5f70e0497d510d84f644340525387895a221a720c27d221a028a066c0cd1dee4e1c848924b1ec6425c1318e41018a04ec04b8221222608dc8185387a72639040668ef7212e426429a84f7018a1acc59d86c306f20e143cb47bd8bf21ef4283471d89960bfc0a4871d25b939068459387019a3bdc212841f1ec639048415387a1164e1c0668ef708924dfc3d08fbb0dea04b495f80a32062055c0af816927594eee13c82dd04f54ee60b480a2a25708bc2c3912aa337089c13e40cda78e033482d9099071a4eea066c0cd1f76470437986ff2772466c7b153cb8a564dfa9dcd1c10dea1e849e5909727723fec9e6802300ea01cc841880f2116030c0c2816d029a02ec182826aa79710dc21d93caa79b17f4978c0c325e14ee68e086f50f421bcc86e92f3099605d49dc93cd21224dec8458437018602da9e6c43d016e030c2fe53b980ea420c4fac39d08524892066c9e10df61bcc37186ff277208841139031054a014c066909113ea132c8cd8f63087a425c87885b9002607443ae82030852162c6649082a337468484b49f5a1223fec0b789f509a63d8c8d5825902ea4c9a066c9e10df61b8c37e84c5212e43c42dc842d2335017e06681030289017602e805ea7734f1c9dc8278a797422c4079082a79301d401a53c7a4361d0a97cc0c325f14f1637f88d2a547468413192a2a7871e7c9bd5337885e4cda9e0c259277f234c951d2a304f14ef612c827886570e3419552dd8b724b729ddc27b2773096c84b53b785ee08ea954c06107ba4aa29dac53508a94aa6954880e9c8302fc03a843b1c7e390496a90d307020f441e9849f04364ece16881290472025a9d8c5b903a617d49d28242a75f10e48c64a8f951e13c29d6d05b1ff60a94068931881d7190407553ab86f210f43614a85802e2a129d4c6cf0bed4e9e2148a10a74b1cfc3f853a3886626a29d0c25721ce47029cfc43308a94e760ba81130a4607329cdc42500b6111c954d2a9010d4e6603487eca72f01d43f6539591c602d29c9c52721314e46131938fa21e028a195c69906554e362658712a7171c049c4c6f523814e1e2959098a70b1b8c123414985fe05840a4538381aa060c0a749f59ff642440b789f4845b08b40ec81fca703057c0a24571a206028a2afc5710abe188a9bfd2ef2381068e0dc81a321a54df605e81ad01714dee2928421089123ee22388fb08954de6211842121254ad61fd92b4a6ef1a742d68932a6eb0a0c1b48760a6e708349b7537180a60a94101802f051a07648c7536f8a6e16029b6c3490d594dae2118448942b027426b83071429441e2159106a2db17ec20b8456953f1bdc37786f30f0e0184214808522da0f1a3cbc0c50a6a2a7a2dbc41522910a9e2d685b70f2d076e10081ff03b60a9c31153458a5e4d129b4c04507614b2620a83b68e2f14dc2d887170fed441e3c386ff00ce4bdc055848b2615284603083c8933f4b247e6899f1f8a10ac79580c3142210749648fcd133e3f142138fd30a5e1152508c99f1f8a109c7e9842b1e564b247e6841d07f614bc0c880b7017614740399106933f28447e9842f1e564b247e680c3133d178e2b385e2933f28447e9842f1e56434c20e807501720e044cf83d2a6cf13c49b1d1df0f7128469b1927d14214d96334812b097d284675f8fd71fb61a545085363a5923f3420e852f25854d8698380a4a6bf0644869535da60e028a964c41f1f8a10947958075088210843fd8fc908463f4a70ec2d92591048608487f282330484158811880ef01dc70e4f5381ee034432082ef1ea603d2423c041013e211c98f535ba1ca1bca9acc433086a12829abc19502a94d564058664a6a701841ed808480bf017c8ac5351893612da9a7d2b70535212e425809ea69b0834877c53721dd4d2e03a843b07a14d2633287bf1001285650a8152a68f005c7d65345886a11529a1c423088d4d0602980f9267f00bc101533d88564bda99dc42508894ce600581e6a66f05e48d1533596362c941d68b30a66710dc05b53318c8a1a92997c50d199b0e143614ccb8c9e0b9c08187588e37032c020871b0291332603a83d29987330c66a8cc9062e3332661d32f19960c7c661532f86360c9466048718502) (q (ReplayFast.packedGroup 6 0x1bf48e0445f8b823bbc2f59071018a170477784ab1f6601347ad845f00de41a2255c5c11dde17ac838804120ee41a4219907d258a40a483d84ab00a2417a83dd2c520521704777907720d241f403785eb20e210cc1e980410b1e4b3482fd05f0b823bbc2f5907101421bec451926720f603148b644aba58a40a483b90690b823bbc2f5907100de10cc1e8907d012a129c25589492586417c83d85ad0a92290a962c5c11dde41dc83491e380de46360278237227941de2f590710b823bbc0628f5b8b823bbc8c6823720523d6c83b8fb2a18b098c8894f5b8b823bbc8c682370472013409a845f004601a486292031eb541de962905f0bd641c48e0816508ee1bdc37c878122024a3483d84170bf64d1422d90770a46478a962c5c11dde17ac8388051082a4b3490291d90a8241ec83e8fb30b5a0594466518d8b823bbc718c13b012d211e2c485a28bd7211c37a87a11c623d6c21285c11dde112429290770de61bfc93e85ea908f46342e08eef257e40a40278237258a41a41ec905f0ada0ef48e08846a58b170477792bf2052013c94fc06f227948ee021809e9c6346342e08eef1c6241a41ec905f1c6701449064e318b823bbc0348e331c6210ec1e8849f017e04ec4fc809723ab063c4d851afa54a11228c6d18d0f4246ba8c6c5c11dde4634221907724964b128c6c5c11dde1bd48e08fb3025a1e7c37f92bf205241f48c68f5b236b02fc03491d4a31b108c13191809fe701ac9ac84be953f1e7c37f87a10e76096451dd29f11a5271e20180b68b83170482f803f14760f7c8388a9f0186271c7ad4a9f8b82417c51d83df20e214d41ed906908664b0c83d803f073641f42d680a10de61bfc8d08f5b00ea4d7c9cb83d320ee09542bc84c5085a46d251dd3df20e214d451d93df20e2170482f839b153e3d6c7f98433086a41a483e9077098a45a491d87009fe74f7c8388a3b258228ec9ef85fb20e12a7e20b92f8811344d40444a3ba0f62a7c0ab85c120be2034814918d1f66014c0af8ff301a204c451d80f4a2fb016c8be4a9fa31a3ecc9ef90710b82417c1cd91190dce19bc2a0853508e21bcc2e0905f0d5a04c425c8a9f07ee0fec9f08f5b01862c842729334a7c31bfc8b490770936441c8344a9f8de61bfc2e0905f007e4be483e8f5b153e45a4834849b20ed4f7e2e0905f007e4a948d7532380b21fea962d3231eb546be223842320f946362e0921f20bd28ee23893208887108422149ed874e28ea2f5ca1d20d117062f585c1018627b287dc05b007202849e286f2a1c7089c58ec25b222517ae01c814701421bd43d08b1d0bd641a403e85c124e6031a58ed37b20ed23ee21c849b231a46bc28d45eb80c2170401c80a10de61bd437f87a1101e41c483e90f901863d6a2e0d0fb028e1704834803901421bcc37a86ff0f424dec83b87fb00ea438c7ad45c1a1f6051c1ee85eb0b82094457145c1883e0f741ce85eb20f615b402b8b1d07761ab459085c111f620448dc87a0a1f74b1483490fb20524e4e2b685b6a1f7105483e84290bd641ec2d6803901421bec37988a30dfe17142a090fb044e444c1dd8f5b04aa005c3f649ed93da3d6a962c4150bd610cc22b92c52726164c2c585b72052094c1138ad2a7ab128c1e853938866115425183cea5f70e7426284270eb949862a083b68bd715942f543bf80aa0efa2f5d2fb0bd6211e2418fb28bdb134c95745eb8bda051c2f5906924c2059442352fb88320eda2f6c5ed20ee4bde21a929a8bdb17b48108fb28bdb49842f590690bda4a6e29a92c28bdb109c262839d086e3d6c83e91c10de61bfc3c3875d233a17b450852618bd641a420c83a31c6638c41ee90710aca17ec1db83bb08e2479c24180190bc23ecc34791d702ca470433e86f9086a440483b8a7b898a13ca2f5c5eb028e29ec21c9077098a14948fb805523863ecc2389308a3ef10647f5c565077529ee2f5814714f647dc7f5801700aa1fec7d99077098a4c24907c47123853fae20c83a31c6638c41dc8feb08e2479c7d9841309864c228fbc4191c6638c429290770ff6005c90783b8a38710642b283b6a2eb005c3fd4a7b8136008404e8f5b1fe6016c0af91a90de61bfc3fd8a7a8bd7106421991f70bf6114c29185eb22ea006404e83b91fe611c4265815f26b917ae20c85650bd545d621983a30cfa1aa48eb864325911e0e3c183b2a2d310bc473514f87b64bda8a0c52f231a162c22950e3a34241f253fc49b097129ee053907727aa29de21780aa94e7096487149ed882a27b49a29077098a10bc83e8a730bf641ec2d6853508aa10cc834839d253643ea539c9ed14a714d422d49ed818a3bbc01c89c780b6028437986ff21f241f24c0c4c524c5254e2ac8622929f06e45e5492b80d21fac97d939891eb4f9c8ba9278919303440a648918a6a071a442c3a500f2470a42dc49d0a311d56361889b06f20d6a207c6371319048627e812087ff1934077926083370b9433140ed87fe03b40cd885b14f606dc0e188c909d2294a0cdc3ff01da29ec0cd89ed0da629cc2ce8a7687ff103c04e840701360ffc18a892b1302096479f889105fe23244e38755110a29fc42d88f50372294c28e85011efd24ae4a983ff062a092c015801901364e4c4e3914113da253c1ba892b0405450618a831b14f6460c53943ffa7e2027404d93f31e7e) (ReplayFast.packedGroup 6 0x515e1ec8e5507be011478a843b00ea0f4c3fd8f0f084250de2bc940ba81602829cac5ad272a4c3a888d1b307b239541ef80451e02028437d88a322214e5626e85c6a22316cca2b4e55808a50cc05f813b012e088472a92d504aa444272ac221027602fc03480451caa028437d86f51146241c3d0827904aa02e405a841d031e062c2248523047250dc72c92671c01395611080bf00d240ec7298e55222608c411c82552729511e2119446a8af46ec782540ba8161beaa0ec04509ce027a8d9c04528ae46cc022941ca8b70ba4168541d81421bd43d0927328b546cea0e81968c2b26c48d986090c2a195c24484bca8b74d0c2239459884242f2a2bc0a128ab4c8437a87a1088e112c27289d8a63f19a425f52a5a54a4c7aa29c07508760f4c96a821b25f951462d6944f885a4d42a26c2ff25b9512e0c88e651cc6238aa24c43d032202f2a23c5ad0be904461108110a88b132c23b815b09dd510e2958ee0a883197432c851aa87f1a742e5543d84b616e40e98a008f2b1e543f4543b826250e60b882a501ed16d621d83d2827316d4153408f809e04e40475437846226c48d994358cae12faa19c0bf00d2484aa18c37504d51f262d689808e531ca43e4542f87361e1c943875ca85b00bc98c52998b5a10a43ae47838b5a10a43ca473d807e1cf42a482270f0a1e0c37892988f5711d423987aaa5731a7495c4e1986f21b0a069c47d01a5118e9758655048e118a069c0d31c3150ae03a842308421fec78854298b5a171aa13d2731e210ebe2a083ae8ef31f3c2a744638b5a096c96e875d0b8e09ec9dd85f70ce60c6c231877925a1332621d8cc8a18f431c3fb91570f9537962d68de4a84b01a48c95423869a080a88fc04f223d49d61649274a8431f6c00291092501379602585491bc9507e144828d04055076211841f2155506e3d0873b2833074c87841118af20442a0bc57927e15056319914ea82705bc0a954118402503e1018125854a093a088c5fd0b45033e09280cf022150362d991caa8171fbc9f8540986f609aa9f8c5b927e1501e01781fc87af10ec1eb54058a92228c8764233887a06541198154a8070eb427954018b664bea9ffc25525a94ff612d85f6a7f7228c8e752b98b5a4ae29fcd1bb1e194a5684f83db1e114a46266839b252929ae2629290847b08f45354207845e081a06ac0d502a9289612d8a24a7ef208c3b286dea7eb03440b79318944b47ec5129266a7e715242e252fda1a64bf496a53f184b617d29f7c15706b14f9e3cd8740a7cb1e6c3ed5221803648829f0c289051a08129efcf050a523bfa1ebc65b0cba01d41eb53d9830a05427f8c1691fe14f4e29590c09fe3057c7f8481d808a057417f881d01494e66211841f1e054e5e292852b1e25400e0969002832f0114093d2a5088d01c60388197093a033c0938110a3f7074c8fd538588524baa9a8c4cd0eb9498e26285b924c54cd626584c520154ca627884f507d60eb42225311851e0a2c0a952ff8846267a119c023016d023e119808ea5cf105c972c53525f14b66297851ca5af03048b6522d89ae48b2965c069017e464a962c3fb081a17a2957c7a126f54a0e8808a36a4b305a43375241a5de027a8f7c43d032202ea8ecc01f006607f28e9c3f7080a17a28dec8e323dd46ce32e810d05a1461e2169186a2db10dc8b651818d662d2242fc85f088545de15281fe8f07012c3c1514f85b24b92867c04323a51d564368754a0fb10948c046eb82be1baa83dc06f25cd41de26692588e37056438d507185b24b2a48bc03d122d41b6215914e91eb0b6c47a414989960522830c6290cc940a629793509f6701248de422d809e08b2746c36527b13a0621592fe9caf0dac9e94e4385b64b62717c36b25ad38662678e189bef01548ec4a6b82b629aa6f2d1770765066621e8199070602f26d6c0c12731361e1a293e494df0bb499449538fd217da123c283050a16e412340fd81fa07fa40ec6fb0b724e12402d2a52685121e11b809683e301bc39a83a5026a0134068816b24a207c4079880510fe3bbc243849f03060442243c06f100a2074867865d07a911fe219929a87e311c409943e982d6061c4648373039104ce026812d232d038e0718e43026640a488c413382ca37940718e43008a0e6c14382851d1a39bc09986db262104ce02d8dad009a361c13f815702be05a46fb8e2f01a23bbc062812d026645ec04840e381c636b47468e6f082a29ba071ce8d1cde105414382850502016c01c83e91bca47040b286f30dee1b6c384839d01c603a472b811308e210cc96485350982165c22943e980aa00e402d8e8d1cde1054143828507e20fa421786db1d021bcc4a4809f08fe121c1dd815f12a637dc26892ae87e3015401c805b1d1a39bc20a828705060a144f086f30db63ecc1f88175129211fc24383bb12a646cc6fb816b2481254e6c3827f12a5075e02281d72381417e295844894df014453783b89d1b3a34814c6fb0dc640a2746d05f1d1a47046f280a113c201146d690611c8529be143828108e2120c6f291c10082059453786f6a0d30e6c373505f884a0a0c814906d0dc600049f74917850a0a0448b502985060a149414fb3850e0a1437f86db07d202aa7adc41f07ba2842777c16d060a061c0a6492b8312134c3dcc16d029d17ae060892a8b83131498444ab8f72))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc283545f80de1cd2a2bc28f28ad05be0b791aaa8b7196c32b85a68fe701143f941fd85120a340fe5451887a065405b544f8512516aa25c6af162a1b343678b36a88b511485183db1e1951161ec83df1e091ee60c287b8a85f06140aa542d82da0712a15d26302d247f27d9c16b1f65504667386cd19c5501672683db1b451ec63d88a36a48716b492153f983124622508ca110b954fde50885c4a7eb27840b49283a5061be29f7c42f0eb94dde34a9428a6e3028421286f50f42417a975c025003a0242953d10109e54a5603783d4830f061c1c35291832614622e1c98107ea1f6c1d685c2a3731864352446f88de008c1e848638a6a218a2e1c5ad0b85056679b81591e49463e12a8579288d44de017801d01f543de34a8e0689db0fcc2764fb381a2463a798c53308b539be02289949cdb278489a86789c0f278437d8a47914644c251dc471232d28be212812694230114953485380ee1fea3f9c43104ce1dfe52380a08e7b48b40aa461581421bec37986e30dfe28ea2bfc16926ed1426210852510a513fe0ba918889c313843ae446382e20a94a16437b85fe057479891fc854f11dc75f4245809a17aa121c3d700ea0e9404d804d126e17aa0eac2a527e9030603480c1242504fe0b89370822b0564a2791fc8113089c04492be82234dcc74685f281cf0a440ff40c9826a447a045c08b00ea142402282a701421bec45189070fde04542d685c70b6a49cc2bc80c904aa04fc13d40c9811610ec03a83d1093e16d42c39273008a0a9c05086fb114604542d692650a82499c07386f307ae0e94284839b0136466470b8175031e06140ea80c928a250aa064c053022224dc06441d59f92513c7c7411581ce011415380a10df61b8c48388a3011601d41bd85091e1616d42c38fcd022a095413c81d5044e41120eac5b304aa09e42e282210a82014ca0881d1048504560988e71008a028437b87810df61cb421d80752332385c0c281d5201e045482241d58e7a4a341138a32822b062c0c7817507ae03268c780c90dd5039e02282a701421bec3f7890711461bcc04580750a12039c2d6926724ca171c2a0811504aa09ec2da92730af204fe2f985f50d9210b485a411581b243741eb8075233251240ba818f031606142da85871cda15e408881590efe4fc2088cdf105a2081c334925a81cf0a9c02280a10dee14241bd808b02221c2437786fb00ea16d493985872166118c8cc84ff027e09547378e730dc6241c451940504d616cc121824506be002c00781d50b8a171c13d93bb0afe151c339831b022a208c0428767075a0c4414b80e68aff171c13d93bb0ce60c6c9fb44ffa166011405086f922021bcc80791a5201e0e6c2d9935109fe5112231c175030a46948074111808a028437d87ef087601d430a82551e1616b408842a78a12022c85b80450736028437985b9216e49cc4c090b0822301d42da92730af249a4783410186e60cdc3e3408b854e1424022839b01421bec3798907020242842d681111f8204c4231875d01161dec0b881910a62072412d8a2e88c7130c91384cb200104461538509020242842d6804501421bec45185c70d1e499470386f70e121b8c483921f075a0444045825b21e24b7413c827b001e0bf4040838901ce039414893ee82230a9c02280a10df6228c2848101214249942a087ef120e096c9f8811104f104067038045054e028437b86ef0de614241cd83db21ee018473386e12642021411482230a86044c23180d90afe10a408090448aff1e1c50892eb020e046c3859157225a15fc3e487f288c70a9c70383db0dc2150c2a3804526420e6c7d980a10de61e1c37d86e30fde241c451842908c53ece1ed8509243e3f32736cf9f208246947f043c98cd20bea080c04501421bdc37786f30f0e014c06c839b07b6018473386e12642021411082290a8211c49a09411054a074404586db0792040489b4e6b82ca1a544994e6787b64532703c045054e028437d88a306f614242d993f88c2b512405e8f0702ea06148d28eca826f014c09b42a786f6142494a909f216e3c247358e67008a10a491189e126421bcc37b87870dde1e049d39385076614dc2308635054e50ba1bdc509075601a492580bf02760dec21d83d1232a434ca198097093e05d40c781851cda18547038e711bbe37c42a485ad02b22332736d0b11f964694806437b827602fc92580690a120eac1bd92132326483404b801b044208c411c877b1cda063c0c58185289618547038e71252237c2736c13b017e492c0348045073627e405a82551cda16b47d980a50df61bcc451875d098a50aa7d9c5ad0736055c0e2838904ee46e43a14e6d880601148228fcd0a9239b405286f70f023eca736c15702b2053c8074615847208c409d861486f704ec05f924b00d214241cd8e691cda427c85884272426483404b9043003608c411c88e313f202d420190b704d650f41bd84cd02aa4032a28d04528a23f82a2ec7e50dfa4afaa2bc28901f150ae85992672081381e7018e07136146ce95f86fb0dc65062888c2210e69395623284a08a1346cc1ec83df008a0e6c72a911128ae028437d86f30dea228c3f787a1285610ec03a83d30af20f44245844928ba14a42848255288e3c62284c5290f3246640ba81850a1213e49878f188a1314241f984cd0be23b3aa2ed395284d) (ReplayFast.packedGroup 6 0x9cc02481150a8214246588d9100961d14a4d80a102621bdc37a87810f420ed42388a7f26f636a2658c1150a820f7c657c03f249114262b38115995e014c2238221022a011405086fb120e32c413c411587be00fc954939b1b1a36f42849235022a394402c8d9384aa51226c6c74729560452657ccaf1b220f7c01f92a5145e14247008db924e63822657c04b0e8a526c1ef92bf0df61bd448386e30f4232bc658c25b1b5d32be0988289051e09ec657817101e647ec00b937b290d32be6c9838d1b691d1609392a5145e02841f6842308421bec37191cb04aa1d146588e51294e3674a24805924691d166e58e8303224662223c28d0512014c101411584f21d0c3a289070e761bbc3d18087088e002c8704049813232bc08a80491b1a0f7c4028a2f1b9520161ef88049b1b36bc3f98d88822b01241cd82c3058201d41359199289206146df83df1b1a36bc6d481151b1d36fe05086f50f42111c9a184211d05012601f80491b1932c66ce94a7273636f2657c971008a4a94a4e493b844e444a3a3c09b051a0a3c1d293c881331d1c00b8037009a013c04c80a10dea1e8449d8425089228bc1ec87f31cb2521c2948e968133026405086fb120e02fc09d8097044232bc86c8ddc8133028437d8907017e521404c813b012e088465790d91bdd32be96a825504f1026605086f50f42492c65783d91962107421d8e510132397a658c0bf249627e40ba91a528a63942657c0a10df61b8c05f924b195e27e405c817504aa1c4c8d283f323963822657c41d024d1d1e6f387471baa483449dcdb9257e1bec3718dcb295647ea3a3cde70e8e3754096945708e20a3c14480f302e2055c83483d9014e0b0c1608271049609646df893b23891d1e6f38caf0e8e109402280a10de61bfc65883d904b202b4057805902ea52cc6ec813b012a08848894dd99bd6494ca504cb1808a028437a87a1268632c4706474785121d1a657cde7195e375614682890ace49fa658c04b145d32be05382c30582092c1348caf013a47146ea83d91961375616180a7058209a412582891c02385471f8ddc995f0b0c05382c104d2092c6ec8cb107b209641458289195a32bc49d8dd5238a3852658c259196137666fd8dd91bd60964024837a9c7f09641498cac9bcf09cc71f84410116372416182c1056e0b143f98e9284e7379c2128feb04b209cc6d58de380b6487405642739fd609cc94b8de284e7379c7f58259014e09cca5f8dab23821bcc37f90c9262a4714037809d1bea41dca5154bf9bce0964212938b80b64e2c05654b385160a3ca59529784e604b494b4feb883209cc7f54de784e6379c8fb8dc89bcf09cc8fb8de6a97b0f7401c92a49bab0a4c17f8dd49bcf09cc1d1828d051e026c01a80751ca620746d58039083e0f7405086f50f4211142958e9484e7110402880571bce09cca558db91b120b0c16082b70476031c134822715a909ce0288de704e636ac02b8e0b006e074c05091f304ce3a3a139c25900ae014401b82c1058609cc2128441056e0a242b2823b018e2b545788af90efe07942dc8e0ca97306240aa48ed91da1bca6f3cde700a2015c6c892bf0df61b8c0e990f11b5d52de145828f030a52ce0b6814c9bcf52cc02a803700ae376405086fb0dc6074c8788de6a96752dca59548585160a3ca4254b7a96e52e401b80a10dea1e8440793431cb152ee2c485a4a97300dc05086f50f4252e2a5bc03701421bd43d094b72973470c00b84710b821fec7418423089214ac74454b787ba015c00b8e01044e470c23885c11ca2512412a91128b8314942e054b5894a16a2a59c0571c164afc37a87a10df6241c1138017101e09e47298255233205d40c294a3234a37d240ec09b103952c63d0879f0dea1bfc83e54ab84b652aaa57c4190aca1782a56c28929361d1c6fe54ab84b2372aa06c04521b30f6495247478492159c3a34b0ba1b25032581cb0316160c7c58b54a99b5e089c70654a79b3a089c70054a587e613caa51ce530ff639faa50ce010ff63822a4fc79f26d536fe30f861b0c2218846df87f31cb12a8e14682891545527690f8ddca93725c46cb83dd1c6925c61ef8970a90f1fec741529785120a3c94b484b8082212a8e2c28d051e0e948e2423389a608ca40ec069290d052602280a5103a1bcc00790dd0291526686b9264a82703441839412a92f006c0aa464b8c96188aa4ac54903ad13d688184f4a9271bcc31a847302721d72a48c52b19b9523e01c83dd0852049aa46c5410ae5522e2b6857380aa120c1de43bf8ae610641df45218a3a128c29054898ada16a2867c0cb219d521e1d18051126d52160c280b7080605522f5c0510bd5520e4a081e512a952061fd86af0a2d51ce0b294729d273a3c74982d0a85b0614a16495f8c1e257a7c4c1691f1151fe3598b3a822b16e408a435582e20a941aa547d82d2057c7f7547b869a03e2a3cc17110c5086606b8152842f085c10c82d0a8ef486c3d05475a4fa42b2a39c1691f6151c60af90e4a33b10cc229515585c6016c8ce80ab04164552a37c63b0d5151b6068816b02a5205e40b814ea6c701140b4936328d54ca62958699265151ae34c8a3694ff14c453f4dbf9b7a36fc311546988463df2a33c045145d1fce2dc87f28e9b14bc219874ca2ab040c1b69154a8cb0344a31c16b01e53cbe0af8f2ea8c3)) (q (ReplayFast.packedGroup 6 0x385482d878b1f62015c1dc8471098a4c2483ac52708bd385602280a10a76051c29a86f30dfe385477580c5273e463c8324e299eae14ec0a39345018a3bac4f08e158de61bfc8d090788e9f10cc8a0472b844e00e495f872b0dee002c9d6453b9c523bac29d85b50e9e3fbc7168e148e9f38a4775853b0b6a1d3c82d9063235238b637a92ae9c5314ec2da8525084243cc7148e2d1fde07c49bf8fb09c5b1d3c82d853b0b6a38cc7ab907521ca46b229dd0f30e9e416c29d8fb10262120c53f453ba2ea43cc3a7905b1c5a38a48e086f30dfe14c43fd9273275e01647ab8425015605d48c483fb09a20ee429d83baa2eb45d4879518fa21641e2879d0f320ca1d3c82d918f1dd638cc8ff8f56a31f107c1ee91a90dea1e8498e49c780d202fc0c289c7244d43ce3a7905b20eb51f4831d47310bf01540988483232d1d3e220874f20c63baa3a7c74f20ea41923a7c74f24fa16d23a7d18f0f421d3c879885f24023ec28c7c44321e711040458f5707b2419483c826324fa16d4a58937aa0eb110404586f11ead217e220808b1eae38a442f83d920ca07c4a2f947d20f208849c8485f90be3fbc97486f50f4241d242fce29026617b40f884710b6a419442f92f2a0eb1104045918f1ead41ce27e85b4a0c7051c0458f57084a0f7c98e805b084a4f143cf505987f61462811c5ad24d13ebe1ce92989eab3ec42f6947c9dd31054062934494e700040028a7292b717b47f445b58b6a41d2378c3d928cd16d6378814712b6503482c85b500860104811948b1f5d16d62da86f1028e256ca069059240a41cc4d6c5ad073a02844ca86f30dea43ca4adc5b51dd2416490285b520c63ba482c8f5320e616b42da90631dd2416403786f1028e108c8118253257e010c37d86f50dfa265445187a124ca4dac2a08a4f112e0fdc1e983d1094e13744d6879d0b26256a7a9c06f046e15b44d68a4f112e0fdc8d84ee9a0c601143788147084602843f986fb1eaa1fbca0b8cc89c4b04ec2434e21807a089c04345b58b6a3d5404d8f5320e63ba437881471c4a388494383dd07be418c82c83a5087610648e1902123ce104c2388faf09864c5498452879dd200e494380a0a63b4c5422252878dea1e843788147268641d28c7d315267516d605385b50de2031a890c227263943ce98787a109ba4daa407c5b920ed16d677485b520b200fc378814707be049c21190748b6b3ba437881470072028437986f50dfe1e84407906321e641cc83a86f1028e00e405086f50f42203c83186f30dfe1bec3f791a11eaa01d496a918f0b6943ce8f5907520464684113911327fe3d527f6c01723ed2d3e2d68b4f24c9388e1ce803f07b60ec41d990f3250e11cc23a81390f391bc67118ee9007244848318fed086e3d5483a91a10e021bd495f809f20464e4c37852db89464d2a890c4331fdb3fb494d90729fdb388c7a9cee90072028437d88a308be4ddc83a4e239c463d4c2df80c50d5a2bb483a82530b5a4e4c4ca804520b13d4e22f86951c4741cc2fd80c514a5387e20285e08f1701543c54891882a4ed23e6c05512911e1621887cc8de341640ab8ee902be05947f68faf25b6051c71187850de23fb40ab905907b6018401f8e1f085602148908113030a030c4484e2387b600fc1d88471026214d47a984c09c3f3fb482c83db00c200fc3be87850dfe1bc404289b90226055c70f8e2322aa14d489081850186071a96dc5ed1dd20f6c20f947725b6139c99053158a56117a979c3d926d1358e02880909ac31a5434e845e9a8335846a086c91ac54ade23b9308a20b059488291c0a55305a491d5297a84608028c8d191257d4a0e0b291c10d2a4a0a93fcdbf04d549268f09122a46b448c91a91e18d9a478291ac6c51a9947863698d809a8f1b143658d469e67334467286c919cd1e463c888088fd73c849798f328f2f01148f083b4870304ec06280970a6a116c10983810b3a164c25f84c104e24e8c232924b0fd6062c250438186ea0e043cb51fb82f24bcc86d928aa2e7021c8aa86788f17120c4a447038e061e2c37787010e9e0f6c836936922e619e28e5c395039d469626b94128a7714ec8f2461584b218528c9c08b018d438600990f0a0ef01141cd84cb20ed1b9e26586e6a0ef1d7437984789fd751440ca82331f5b01cca0480ba936b16b44da4e51832a147271fc13114fd38f6061935e9c2b057c8d446e782be0e6c97486e7292619ba704c1031bf74dd49aa4ded852e4adc1154deb85b2037c14d4de780a60a941024ddda8962cea6ecc5bb0a7d375634a89949b7f02e41c080b69963013c7d68094952f10dc22c4a7780b629da38fc71f0e7e2a5a579c3730d1909ce0268289051e04b4a31404984e6379c0248cb105860b046df8dd515e601a49259485232638f46f68ddb234a05d413580b495e736fc16182c104d236ec12c883b05162bcc1448af1084a37546ec8e3523fe287418e87011c221bd495f94ac9bb3471472280370b721dfa6eac2c31b2e526c4f086f31c8a4bf437f91a11b7536fe2208dbf1bfa36a46cb949b018e2784939843b00ea39149bc86fb07a61fbca0b4dbf83a64afc37d86e321e23912658c04904e632c26d4c04f1ba932c66588e449b1b0a24147891c9963108c3a2d3430f42049c39d8509800a43c208ac4d305160a3ca5c40998ace07fa024c0991bce) (q (ReplayFast.packedGroup 6 0x43b43ed87e50dfe442437e8a7301412f660618890979b022c40e8e38978f0a2c14784c309964d5c6f84bc387da46ea5dccdbb102636e25d5c4250c29049e01c8126961f00e46ea4b0996120c5c5874b9f8fba1122585c25916162872596ce4d1c0646446e045138a260e1408686c10c321282595c36d020645622b7c56f20d52ca6697814118d52b3e59b8b390d8a2cea3b1c0450ec60ed255cc3a707461222558cc27252630d245ec68d13d920562b385fc8fa74cec3138c1e8f5b2f043628bc28e470b9433246058d0a43f2186c43d0d6d0486186812106820d0c1988345062a06f425884a7034e1812247c10909fa123a302cab50fa62ce45878acf165a13f40a083690212123e0bf87250e461eb43b2848f0c0a0c0a3e9c4e915c91e463e9879109d213945dc47d3992e32742738bc08f232cac5dd46b987f2102c2f446b780e602da330cb2923610ffe1ef819686bf446c050430d82420d140e081bd16520d141a181c123610c0e1b4830285db14041b886b882430484176911c806b232c0768034833722f445f803482430484098899a816b01a405a412183662f3491a837724de0c341ff82ed178e4a140e08d7902422fe45d58c33183230bc611850126762052090cd79038206cc5e6923506ee49bc18683ff033604846008791192a4bcc614412187fe2f340d98d790242066e3148635183904861ff830d24de48d41af8377179a06cc5e381c1262a0bb494281211af2066c0de8ab915622b1440a8ac88337305c6148c2b185a18d433087ff0fa61adc61385ef184a164c6148bbb033630b23c8cc3f0f2230ac40a8c3a903710648df412197aa2e7c5e98be517c62f6c5ec86350a021b1c35c881510362f843d68121095a2f5a0cdc19b0ffe1f4c12d86b6978f06cc5e681c107fe2f1a40ac6cb102935e617686411af14cee31586311875395e3e98e56a63b0b94105822a992b1b443638c3c9763051c77183dd20a91e466158bb10a0230fa1f1c79107c52ac655f8ab10a022b2240ac661102a395a5e6c1c107fe06f4098899b1653055c5e68b28965732542758c9c95a30fdc1fd851c95972cac98e8ad109f62b2a99bc1690b694cce22f85b50a52051a98ec4fd0a022cba91ac2ed24694c561768375246b48d4a27530f8d9630fa985cc2918564bce3628c2ca53330dc3628c38a5271b4461b420183b208027c4c1651f112cae59d8b2b0a0a2b32948c5670b514a3e34a83b8a50f1a6489d83b8a4df19641bc944e9af71b2c3688d7aa4d30dd432d821b289d48d63048d7982620ab26bbc6c5193d30065fb8bfd0d9630026b3cd791aee1b1c6b3512789d613a45114bcd89d613a459246898d3a2f32186c1a703660c341b986892356449a344c40308121a228f0c07326650c361768373055a182c18651b196522afc2728abc96532b1c59484e7167146b6020857e978f2f245e684e5178d08fe11f8014a31f131429292b68ba317443564a378d2a28da344c3fb0d1145d635985271ab533f637f875d0156130c9854cfb8b2e130254fc425153e112267cccf919f61b3c67e51418e764494891c25b00264a02883c1f51cd143ce34186bca1b70e6c93150d58a4e4c220f6c03d010507a60f6800503d102c62dc80b0a0f3407c17f8fde8d13449c18680d109ae1a2283ac2c7057208ea835c3a3252641aa837c49b087204c429880d30ff629fc9d784bf090a160c334862300ee13449485065830a27e2831c6fd08f1416e987949e929325249665025a0de436c99b484b82ca212a801c53109a64fe27f9c41526893fb67f687fa9fdf160c6ec4fb18bf6294a7abc3fb1ac70e8c947924692930314028894908f614d409d8891012e358c2cd8ff29eab11e4775c15f26b539a617593e29c5707d482b4e298d9a32826f5cdeb224647846a74e2780a2388e03780949bd71abc91a4d478d9a351a0f8c27303e12a8e21890d494670344937481380ae2a8a3dec6391bd517ae40e85ea8e2f207440940cf80d6033a381c0bf20051b9e0248e6883c7011c0f145478a8e1c5a344c09d0d11012e0258a328a7710b43de41dba83e076a1dcc3b90a76051c381853b028e0ee429a92f9082a416c061845b20f238ac713845f1c46419421483db2446409490f86e70b6a3ec42f68fee9c4738f49a58cc925aa16d4245857904aa10b426286b30a4e1ef2680c68308252bde2148e228e073bac1c08dac8dbb030c22d43b99eae0ee4218907887731c0c832853b028e14d41dc841520b601141fd8f5715ee1fec8c4805902ea062405586dd1fdd2bde1dc8f570a76051c2da85351a02113c22f90790a4e098c3598af727b62cea680c53b028e16d429a845f0a4e117c2da907904c61acc68093db1ad9385629a80c502764e8c04b859308b51c0e29d81470a6a0ee420a905b07f60fdc7ab8e150b6a38a490f8fb10e063bac0628f548e0714ec0a38535008a1c0c945933702ea15847f75025889e3d5683a8b1a9c5314ec0a3853507b63bac062838108be41e4293826315ed385629d81470a6a38541ed8eeb018a04ec04b8221046e41e486290249c2b487c8838f550e331bcc88c43b99eae38a42da8e1520b60ee483280670e321c0487c90788e3314ec0a3878b1f62010437a8719014a41bc8318fee877316d41dc90250a76051c29a842f273e0314775805b044e4f021dcc53b028e) (ReplayFast.packedGroup 6 0x12448b0811c846318dc0f2934f045504a6211905e80d704a4036806b276504a60488093046204a2374c68f26cd1b9e1a586a88c4316e4214879c8c3f11c444b44cd886a452a22bd0df14ed0d7e0db8d4c851f0a2c147942e858b2f1c2628e6284ff10dc061845683ff15942d141fd835e02da0fbc58b199101ee26e8fae808f011c2fd804700f6187c30d82c3058207dc74780c30d7e3a540fe858903fe06442998ad1268907fe7298621058a39fc25086b316862cbc1e18b2283fb030c21b80751c7a4b549788e7f04aa33249a58df5099a1acc2bc848b0a4e14ea0fbc07b008e030c03d804705820b0c135843725fa02ec0ba81fd0996057c03d804705820b0c1358dad0b6607fc0fb8dae83ff00e44f089950df61bac34a86e3001e43c474b41fd80f6011c16082c304d636b497e8437017606440c28df31bf2363c6f7842d098a0e7491241f79b3a0e74214927a83df35ec6b341e1807209fc050407b80f607da076d49913c101ee03d80470b1617ec0f78dcb1b9e37240768d8906be372a076c0ed259a36e4a2e81e083df011c2fd858b0af201ec0fe80ed259a07bc74782591c1610c49d841ef83fe3834722854903dd07fe13184310b5a17d43f486f517b507f602385fb03fa36bc6da8dab04c607fa0fec2c1008e17ec16182b7058a486474990f71d2d07de0fb804703fa372c6e78d890bf637241afc5ad161d07f6a5581f7008e07f46d78db50bf636ac0ffc5ad03fe4e4c3f98d9683fb07f408981f7008e016c2fd87a904f24864a5493931c8a00fc4f08e6d0de60f6c37f8e59015a4ebc2178e8283fb07dc0fe870483ff36440218995257e1bec48387ef04f61b2455141fd808e17ec160807b058609c4a5581fd1b5e36d46d592a103fd07f62fd82c10c361afc3d4827b04f20e2437391a10e021bd40fe845106be1ba20fec1fd15e91b9e13d83890582186c35f86e71d2d1ea602d82c105860adc16287430e8220b437f91a1015a3a4c5e18e968e0b36243828389295643a2382cd891b9e011c160861b0d7e01ec161827129561b9e29a835f99f20d7c0408b7316de1b3c5b8435f990231ec3678c7c83fb020455641f783ee011c2fd93a30dce011c2fd81fd1b92373c6dc828da83244240ffc7db26ed07f6a5580470bf64e8c21881fd1c02394c72f8a2528324a8471a873b0fb61d0496687e904f615048bc86c90b9507f6a5582c10c36011c35f85fb058609c48648705120e09ec0fe8451049a32fc65a86cf1d2a2c2c70741fd849a2b7a0fbc07b01da013c0fe85d50a820774023939303de372c6e48bb90b724fda0f7ca731d1e1fcc066407b8b26088402385990bf607fc11b807b03ee36ba03dc0470b2616642fd81ff00f610cc1e98059046e08840f78d8903ef52ac88789e083df098c21893be80f7011c2c985990bf607fc11b82c3058209c4162828f00f652ac0fb883f107607bc56f41f78442011c2fd85930b3216740ff823706be11442d682c3058209c4162807b0c361afca55822104f21d0c37a882d0b8e0a340fb86e90f5226444c989368f531b143638d028dd327846da428d851a0a241028037014107fe16182b7047603140ff46e785860b0415b82c50dcd07fe16182b704764e8c96682c10c361afc1108271058a07fc373ce931c1a372c5858e5883ff07fc1af86e70a9236e460f8e008dcf36ec60f8e3486bf372460f8e5283ff2cf457c85ef1681011e0ff87a91ce2011c1108dc104e7098c21893bf04f20004918874283ff1ea4023822103fe09cc6ef427fa26a399a139ce7104b609e49c4874283ff1ea402392cb03fd08962ec86c513fd07fe11082c3056e368c11d859900a64f842b98e39011600fc1248e79028e0e341af40478f52011a0f0cdb924ce36ea076c04f283d02c629b87d50f7e154a023c0b118320a2473880471b46089c70188131c7203b404585671cf207fc8e0824904b61bec0a3890703bf0e3413d40ed9b4648646e040478162036460c861105860b0431080471b822f3440e8da91c72380c244847704d639c4144825b01d9011e16182c1014e09c47388263183202c406c86110c420a2402392051b5238e42448e0308ee03b66598cef0baa079467f40478dce011c028804f1c72525470140478dce16b4218826301da38e44098e03008e1dfa076ca430a821524a0f8e028163306416182c10f5239c46ef8c331b461c0c1388dc1016238e440980ed025a389a076cdc104c62cb2058ce710862098c1cd8ddf009a0a2463784471c0603b42a481e103ca1b9c4b5896d195a24dc2ec8e7900b233cc2dc8a0101621a6426184cb02ea051c0b78df081db08946ef8c6f1ce210c4131839b009a361430f82c304fe0a2c1448cb701da09cc6788cf50bb247140ef8d071c9a162473c86990c6619cc68285b914024fa42bd84c70dd131be73882630c360b042a0859704e617542e986bf1cf232ec65f86c5197909ce218839b0dce16b493287db0eba132c1398df09867089c7018813088e38e42a085670dce022c9328dc1242a1f6a3d4c7a900911ce639c8276983f019c2158263277d306630d82c305820adc35f85fd0b7e01247388e7904d6096c60f8c6f1c0609241cb8c19028d307e16182c104b650641358c6f190244242ec874118fe1b2413b4c19871a31ea600c87317cb1b344354bdb81424afc0228dfc94e7)))) (q (q (ReplayFast.packedGroup 6 0x2fe469980db27d121c62cb859d0b2232246948d1118be2fec69b8d310102079406d8103282915561c08333037a070c5bd834716a20d242aa445d837a11723b4cd1509d2343a355c20f165518561058b2a88bb0e04199837906de117416d82e716e911760e18381062a0ccc1a3834906f20dbc1c4845d0d56343c5fb8c5b0c2a2dea355c221062a39042aa84e918c6345430ac1030c0318b4485445d8cbe0e041a4834706660c541bc836f0c02117430a8be717fe2d445da862d0da2040c33188f51012089c4ea46158ed215562748b7e88bb0e041a3833306f20dbc30a438186f20dbc1cb884111b606dc0e181bd03560aec169911522fe19ec1c0845d0d5618042aa86159a1e2fdc5bd80db020618522aac6530aaa2f9c5ff8b51176a0a0431686d1041a198c3ff8b2b04d62f4a2aac7690aaa2dd23b4c1030ed213a468a46ab9a5e2ff42748d3888bb0e048bf837906de236c0db86ab037a06ac88a839705a6070c420845d1c321a140a8867b0d0619ac27b8871167a00c400f88d501e63e22438c6530bfa16fc2ea8871177e2ebc6178bef16b608340f285370c6e22543e8854e90e321c44568c6b16522e44472c1030e4d21c6190831d1a4511761c0837911b60dbc3558397057645fc30b86850d061f0433d860b036e06f40d582d3038621041c48e1910e2113c22e487190e211342fe85d50b4922b622f852b028d2256081937490e313dc32984130062007c0798ab9115a22541068935115621c448948ad9142449c43b4895912a2414525887111c92256081883526ea1f4c9aa438186f20dbc42088db072e1aac15d917f0c2e1a1434187c107021692438c32109311f063618589074a10e42098b3d08bb176c2fe438186f20dbc46d81b7037a06ac88a839705a6070c420845d0b160e0222ec5d522fe1a0c342837906de236c0db86ab037a06ac1cb82d30576210470c85fd0b16030c59e827104a62a1c47c8929112a269c0ee845c8aab15545bf476981b61856721918b0235180662a8c6117422d84631832909311556368832908bd154618e84998c5a036c4c48e4288bb193c1b48283020621c43b48bdc87030e046888b7d1a6a2fec6448d2b020618b406d8a2502361b443868d3722ba19ec456829b03ca34c21c0d11518bd0dbe1748341072d0db632d821b05a10cd634a852b19fd001612c86150b660014000917081ff15443008554812f395c3e0406b818a14d422d8e150bf614d4062845b0276025c0358d49222e011c6bd917b0122013c126845d1a0e0e042c9833501fe209c24e89b0866b04ec29a80c500d6073404b9117072d03fe09d8097039a071c02392eb1a9201f419a83430696209c361868d0b3216744d8853f19c203fc24c86230c4a0dbc573836d129232b46608cc716d6083c1738e0886db0dc41b68cbe92932aac14082d9023e1c2c38a91591016083c3328cba86df31146248c4b18a231345af8c4706de2ee4141820f05b21f5a035c535018a116c09d8097104e031429a813b1a92025c22d804700d6183c08689b1021a064c2508593274501ae0868535018a116c023813b012e35244a4859d098211946c284a10912064c026806a985330cc6144d85818a46542444d7b8a6a341c22d82c9039a0de44138d7908ca16742604d7989424d6428e4d498cba50d2683c40321d52e7e2958b9f239d1e963d2937a99f3341c7638ed119f23b3434a804519e933e66838ec719f23b2c20b92e51d361fcc7674d0782ca3abc67c878b1d952a5e0618a9699f333e40ab81651d5e05a47628d071a9135ce0c881c89a933b3c9b587a10dea4afc6a48ec29ae30a9489b8bda9acf010c6824d49854a04c42b39319005e2f6a683c52b1da1341621291ae99f305947578ecd1da214ac34a8cf91d86010c67fc9d9235d33e667c948b1d8d33e67668441008a022c5d58e9a99eb16cc4ca4cf19ad235ac3698d4299df06fc04a4ceda5de4afa675c4210a5246ba674ce310316475266bc7e9230d335637f85ad0eba003487c4cd38bf6116a65bd1bd0256472a659cffd07b6401a64bc2592225320632e865b079d31fe2fd8433258131f66b88d730da6352263dc41721e931be070898c85ef0bdc17c84be986730cc66a86c519a530ce36686c919d130a66768cd70da633aa60fd47b01e9050e0a1875c983303e414881e8980f2f1c12486b897b709246f34bcd881610243468a0313da1b1432089fa978f1a8435189ec87cb131434a83e49773083c2f787f68ed3082c3b0880b1c851c9e1b4882302fe1c9c3b445078d66461c2fc83f30af2141c245929496e711c493047e5a4ca1f6c3f286ff0dfa43e400080a096e314949bf4b6f87ba46120f6d39d03d92d0e0c2816b244e497c4644717817e1c5a5a0c67306052cf621a844f082502ce059826c965f2a4c2244b2d965a302c60786cb180d2cb65968c3d0d9e30a2596c6cd0dae30b2591d343218e3d6a587c4dd28512c2e20b8565076e47dc00c83a30bf6479c23d92f7295e48f433e84d895eb13148e786950a4e4ac43f04a7384c64742521c5090141289606d811b231649e2500c2e10c5641c48af82aa93230bbc32080fd20ad1ef63de915f1c3925b6268851692d70d448b7481d820e047a3d4c081022d1dae320876a8297052c185410f8c820bbc157410b821e042a382c345072d1bae083846101be) (ReplayFast.packedGroup 6 0x5b40c492e081ab060c06a441182ca1042255c4ab09e517fe268855e8b0309647b244b78cae12da2a8cce319ce1b2c66e454f81f2307c82b450f86a6475a276c42f098a459a247c82d0f6614ac34a84ed2375113e1a282e924990ace4c786d313150a6e269843d1ca108c616c863703ca0a6c1188753056624fc3d4444d86ee0dd405d440782060d8c8ac429985b2036c319832905310fd60838e1c87030b7429b820d03ca18dc14b874b0ea2455c3e787fd0b02153c13a85ad085245e49f285c686cf4cac051426586f2045c34286be82ff3e5c2958f8e82fb195415a87af0925045e08b912f0c71045e1c0837906de0c541a38349022e06ac3e0826502fa0e540de836707ea031c227844d080e00640bf84e91205101e68086be803300a400c80f287eb0de432c804727560a720bfc265022e05040be837907020c541998347069206ac0a881bd09ce13a4287817f0d7e19ac155810302122e1c2528b8a82ff06ac1c08347066605440be8265022e050428784e906d20de40de8349062a0dbc1fa8b991a46040c16c80db055605fc2ff93dd0e490fd60be826503560e041a3833302a2045c274839506f206f41a4831506de101c1fa8b78880f050428784e906d20b9c0818835091e18042038d1a8a1f149c96744078cb2011c10482d1093a1b0a1b3c379070203141b78315068e0d2408b81ab0f82070c0de836687eb0b6c2a883f509d22d921fac3f5060619ac35f43f58ece200c721436786f20e544fe8659008e45ec1a3911f06ce176c126436786f20dbc1b383790cb2011c70c86bf0bfa18643419205019e1224287892308250d9e1bc84c10972167452b86bf1c321a0c287841285570504393429da25202f2132c17d06f20dbc1c08315068e0d2408b81ab0f820e540de8659008e386435f86190c161a0c132887516ba2cf42fe85db0826143c21e80c722f6481406784e516a909961bc86bf0d06182c30c8e1902fa0dbc1c08315068e0d2408b81ab0f820e5432c804704ca2fc445a8b3d0bfa176c209850f087a031c8bd920509ca2fa4067c489019e26c439a426586f20dbc1c08347062a0d2408b81ab0f82386435f86190c161a0c1558367053a09921b3c4f7062a2f444588b3d0bfa176c209850f087a2f5c0638603240a036406f848917a90aae1bc836f07020c541a38349022e06ac3e0912f0ed10a7631b86330c5a30c42cb8c3a84cb0b641bc86bf0d06182c30c8e1909ee0dbc1c0831506660d1c1a4811703561f040a881bd0cb2011c132809b0052101c00c88a701e6040c155870b0e9641c414e8297118201f40ee8489018e2c2c12642ab86ce1c8412c8180853b040c16c811e84cb0b6427b8315167a17f42ed84130a1e10f4063807d240a099408f92df020e2e9a132c2d90e161c3438a915d10160aac4c68e4301b2122460e8ba50b22040c1b382830e421aac0c08c2104ca1954595417d86f20dbc1c08315068e0d240d581c3037a05f45ab8ba918562fac14e80d901be305c1fa80c50d7e17f430c860b240a12221fac381068e070c0be88c506920de41b78315022e06ac3e08e190d7e1a0c59e85fd0bb6104c21e80c6853b0b640819165103d05f61c081c30356045c1bc81bd06920d1c199831506de185406c80f702fa23c45b18c5718da18e416c8633103e19cc629874b0ea645741b3817b127e20043a4417d86f206f41b78381068e185407b847101b2070c08b8349062a0da40a0829d1726347c533810310e21c943b3817d02fe0c0c21784c50cee0fd2438c2d90e1f1c3c08d429d822e05041bc81bd06de0e0430a80d903860c545a08767062222345bb863327d20a7416d88711721223608b867307020c540818727110713dc70c481f85b24fa230ac81f022e18540a0837906de0e0418a8333068e0d240d587c102a2070c0de8b930ce6220c2ed81651f2e1a547c94883911a0de435f8e190d0613dc20987270a1e04245c448718b2e16745c681e516cd207e08b861502820de41c083150206386435f84f70cd61c9a30ac61506f20dbc1c0831506660d2408b81ab038606f44788b6318ae31b463282d901b619cc31993e90e961d4c8ae817b127e200431c8c5306ce1d26411811b020e319c2528665165118e61bc836f07020c541a38349022e06ac3e086388c2b0de41b78381062a0ccc1a38349022e06ac0a881c3037a1abc1c4861509d631b231cd1f50d061da230ac283028218542758b928c2b03747cb8dd709d6347c36c82d90c72207c4c687490e9609f430a827a8f83070c1bc81bd071200c400f80f31c321afc305866b15721f04463912714d11f0627b845d09ce23ac44585558282239222ec877149622dc46c88c305b241c406f915f27d1038607080dd11050ac631b81e51bd908764008e42822f06ac1c08349068e0ccc18a837906de11742aa82b11a26274c6308bfd1a72274414082d90206036c9f4874b0ea624fc08b807d0d7e185c34286830ed233dc3558d350d861f0459e821d2892031a3b4ce19167a17f42ed924f04d91aae32986aa856315541bc838106920d1c199831506de21c42cb859d0ed20acc158810318aa31045d08c5918ba036c04082308ed316742cb81c3112a1da45f34895915a236c44a86370c6634ca46dc2d917ea243c69348ad85b22ed44878c86912b0b641068081023e37b438681e522ba)) (q (ReplayFast.packedGroup 6 0x9c200837506f20ddc05e8581115608dc94d88e5818e219a455c2c105962f1c1bc8375004e0ddc20080bd0b02092c4ae4581874617642c9895712d2160449e46ab809238e215dc2bb125a0b4e2ec890c857702ac1d483a5126a239449886c50da224e449283790d7e1b0c997866b0d0e13dc28588df122a2484141810911560aec16982f305d2162443c89131252390c3ff86ab04d62442455c379072e06ec18a82ab11552396496893508160fe42c8859705ea17a448588e5072d242e1a388ab09d213ac49284af123d23fe316853711fd240e36986d514c523fe2a687bf043923e6013840111eb02e40d580bc91e30e0c53248e592520e8c013840106ea0de41bb8911127202f42c0c5ef0b01236e15d911c918b24d436489389183196433d89ec916b037c7cd435d836e0d72458c86f10d61b4c42448ad942e286c3628a1e914f096c2c042b3856625ca44ac895126922364468a88912b24643698930911b2a1c36989f290eb277c50b86d3143521c654c8a910d9a27da3e0ca9515221b4c4fb47a78f4e297a3d4c86f037229a23d3ca950da22a423c4c13101f11da654c86cd15211d5e4d186cf136d1d4e54c86c915291d2604088a08e4b10241d1803102ae05a43d3867782be3fa2331c64d09111896215800486cf107c1b34615842a162222ac9bb1176180418e9107132d08e627589e2820b49744f140c5928e0c5c4a040ab8c2a04149018615020a47fc0558239018a05947e740c5815608e40b481471cf239f4062801f006249444f6815f234a404211cc7250209047e0b4845e818b185405380c5015644fa082c615014e031405580c70276041430a80a7018a02ac0638027223d041630a80ab014e0314063801f004e04ec04a8221020a055c1d29391215d04161d286771f8e185405380c50156031c8518455027610947308e5f00fa011411c89ed0c4a199c0b2887711aa0b9c3318809127e047c0818105147d08e61d286771f8e185405380c50156031c00f80270276025411c83a3074e182c157816510ee22dc06f8489118519de30a80a7018a02ac06383a508aa40fc00f8677004e04ec04a8221257e1bec39686f31cc2397c02287490ea612144f68769018a102420083a502ae067c0b5900921ca42a40dc87570a311da600f803101e60a449e64757874a398472f80c5081210040ab819f02d6402487290a9093a147435d89b08ea7007c018894d01ea153c0dc84c08e93007c0188471075a306233bc3a50156428c22a94670c2b115402280c50156007c01883a50c2a19dc81f8f71257e02fc37d86f7288a3c1439686ef2642089c0448e2108e2044c00581e70522037c07c8fc68cef185422a80c501560e943a480bf011651142df8753208e19dc7704753815611540628749017e488ca068f0c8e93115402280ab21b23de230ac455018a02ac01383a50c2a1d247b880c707b2487c0648f2c8e931154022872501421bd43d083a50156115406280bf288a4d0c8574725a81a115233bc54b0dc24c840f086f30dea18d411187870f422c8a30ac455008a031405583a521463de405f80a11e1a1bcc37b86fd0f0e1bbc3c090bb1cee39ec57b4455818a02ac1d1908f08aa3d9c05f8efb07460e94a5e90868c070f74952445581560e8c8478455074a421c20f80c5004e029c03380c711a61c0437a91c101923efa22ac3a3206a0e9484380ab211e03145b792bf1df61bcc05f86ff0c290f2609583c8818b02ac1d183a5018a11544269445210e0f7477d4455818a02ac1d183a5211e511442640c5803e009c47f40ab87f2100429a845500d602ac29a80c5018601141d286770e4a01841ed8a051416180c3768789010a044c25c848b267a4e147c247259ee242bc90b80a08cef011478287491d59180e37a941c818b01ac1d18efb0a6a0fe497c8f672432426a055c53507f20e8c1d280c50156421c30181711f7e470437986ff25f2185684d910b1ecd180e06280ab0c0601ac1d18efb0072027c41586f301861bfc7b391a12135180e1d18e4b1c92102c1fc840102ae05940af8fbf0c2a3ffa055c0c500d6180c33b8157003e00c41d2816502be02ac9679009026203cc15292231fcd02ae238840b08120fe4013840100620e94988814f25e228540ba80ab1f8e3cb41ed928b0eae4da2055c03112560e9424289ed1cc23a2c6e98061084e4874055467782ae102c1fc84011b6e36d40b2815f1d823b4430ac485142a27b2301c0c50a6a11c4035860302da19dc29a83f9074a41a488c83db0de64be485792151ee1180e29a806b07f24be430140c588be1854062853507f24be230ac53508e201ac1d1802708020e940ab872502e64bc430a90871df63efc7b3806123821bcc37f90f92135185622f806b0c2a3ab403583a51e0a01143a4d25504c63c62392c15708be14d4238806b02d61c9430a86778cee3b42392c45f0a6a01ac1d184011df63ffc01c84cb0e1a4b0c84c470d8d3a029488184f28cef01ac1d28f0507f2100497c8ead258610ac83b8f190b5a3c5a30ac04508020e9483483db215e4b0c2bf90ac818b05a41d183a5018a028c37986ff0c063d9c50e90868c070e943018f711d5a0f6c45f460381461bcc37f83a50c063c148d090ae8c07028c37986ff221622fc1ed8f18818b05a4062882a8c0322ec4dd832113fd15be20c856e8307) (q (ReplayFast.packedGroup 6 0x21bc50d8a8914fa47d41c0860b13660bbc1cc8bb104920d34059887b055d0b4e07e80c504ea0b4c4c78a690a624f6a169c0c501fa11542cb859101560e2c13a82dd0b7e00cc00f802700620b4c4bf885714b229548fa8653041a18bc29b866b0d0e15344e287cb0506455c8ac87f526e6123451e80b3095a23cc081888e85a703f406284550b2e1644023865901560e2c1c6827505ba0e241d483a7265e0b4c32084b513da24bc2548531095e19ac9ed896f110225e44c2898312f60a0c083863108c2194c9a642d38442009c200820505a602dc136883e85a7088420483a3003e009c01881b9037e053c04a82d30e620d6222ac0ab071a09d41c483a9074a0acc86591f527b62234335868709ee083418b845512061b4c15d850b10d6274c4808a490372042415588d488ab2a7443789d714d206e40d681bf11b2241441a88a0862f1b5436b8a9c8287240c54e86d714d103f606280ab074603f40a182890c8e0c5c22a89ed0cf616021bec6cd06fa25a222ac38d1c250c5e144838904420d3c5e382cb059e09ac7d54143818a08841028143062e08841cc431787460c5c5e38d99044e37fa0a1c0c5044208141d1814305a60e6600f80272279050e1c680aa81fb02ac32b87410c76031411083a30066009c334814305122f1c82b876b0ace032407e85d9071a3b8c39291ff10ce20447a780c3028d050e0628221040a02ac32b83a3003e009c0a184b5012a0e341698bc7062f365c1138dfc85a73b8c113901e840b00cc00f85670405050e31d8657018a08842df80ab0746007c013840125861aac5e389ed073219ec3ab8205227a050a102c6cf08a9050e1d183a51416271418b8bb0818b16fc05583a308020314102814305a6195c31d88ab0ed212bc25292c30d562f1c4f683990cf61d5c4b6887911ca249243cc3a30b3a165443c905d0b6a1acc54c476991561da448f859d145922ae32b803305122f1c82b8567115626442ec892c915738ac45547698cae1d04334863b07461da42ce85951156242c48789ed0cf62a645098a830d9e0f0c52f84a91489243e1c68e109217084c2df83a3178e092416086ab04764b5c134474187460e9471a8bc70e8121e618a83170e8226f44e583c313811da632b801f0062244c4728925096a21e407c80df071a1da2472c6cf25a624e23b4c3a31f52376c5e342d3840a031496982d30286081406285bf01560ea41d287690bb229844b082e10d9a2a0454688b18c5214dc9a4854c8ed3102c1fc85e506fa2a42169c143040a02ac2e98769040a03142df83a3074e19641c1867b258e0b4c4d04143828622c44a348b385ce4182458c143040a1f1e2ec89f685a74bdc3554205818a050c2df80ab05a6242c10287c10b32164c43a888d0f8e27ec11289ef13fe052c9ed862f0a6e1b4447484f70a9a27ac3e5850b225a279c1e1810909251f1e05582d3040a242c3e3837d102f2a843648a9c8f8f031447882d28e830e8c1d2838d20a90b4e06281430b7e02ac1d483a5123224d444a88c50daa432c49689251252165c99793db1236249c46f84f70a1618bc29b89210a9a0f0c08487cb225a124a062c14301560e8c0138401018a246448882d3126a231436a8925265e1ce2169c0c5125a03141694739817a229a1ccc68128dd08964fd8a03044a27da1bec6d30d9a2a942ec8a98818b050c05580c506fa25cc1cc820505650e660558399132619645e38047130d0e6636689870b3a262a1bec0c5028602ac1d1837d07321ce432b8bc704b639121ccc3a3004e100432c8399178e02f412c8dba8e730e8c2c089f71406011c2c98bc713e617bc723458188aa1b3454885d912c1115654c85d912d10e661c2826e86fb050c05583a3004e100410288a7017a052c15d8a9d0dae1b34534932f15490aee05589030da61b249978aa0829702ac4ff89fb0d8a1b44501932f13d503160a180ab02960312102c40b07f216742cd85e0818b10241d18027080200c412588ab1216251c4b08e690dae1b344a88969222a43444a18155017a031483c8c971e9d052e0a180ab074608dc15d814b0bf6160439c89f68297159c11a822f046e02ac205840907f2009c2008031040a17842ce8277017a052c40b830a840b00cc00f802708021f1c340837d017a45bc10285d911c90aee0a180ab057608d411782370ace16fc20583f90732179422a85810e8227da456c0f31f1223423a0c23707461ce61c6905d1dc64a8c7a74581804e100406180b888ab0e8c01384010d56239405e88e31c2e384c1c68454873308d41178237008e17ec2ec8399018e20e21ccc3a3004e10041d280bd11c638dc6cc8e47291e38ea15dc2370ace102c1fc83a3074a17842fd859d10ea2ec413b80270802385c1c6860084ef031c45841438156102c20483f907460e9c1d282bb05e216044858143072e493416582c106f20dcc47c868d134217842fd859d115a092c11b81f5018e2ec44378845063e210a0a1c2bb0b02242c1c4840907460e6401883a504920d1c19981530e7240ac7ef890f2066096c2dc842904ee25bc45981430e81243e1ba8a648e730aec1c983890746299447c8739192e3d9239cd41904b61ce2485c40b07f2179c2cc86b88b030aec17883a30066007c2c08397068a0d244ae80470ba62f1c1028e47163a37fa455c40b07f216742cd85e48b03) (ReplayFast.packedGroup 6 0x25a2134c121005a02ac45d826911aa155436a86cf11b223742c0c63b22a1155601680ab074615542c088d88aab155445b826911aa231c25a8031003e12bc07a876b069e22ba2aac8c704d22354016840b07f20e8c00f83a7080200c4148855510ee03cc2d088d90d5a18ec24486a51186285406f8fbb1f16132c2788a470f6d168601680ab0746160646885638d2a03322aac269096a2352134c121117600b405586d30dae1b3446c88c711ba1ab48a890d1062a191432388a9118622dc5008877118e06fc415412184d2048401680ab07461ab49438a948a1b1b2c548445d94be23444d58a99139e23f444c831d0282040c2808726873329a419cc4e714690bce31f8ab884ef12bc07a426982422574090840900620d041a383330692054c0fe848d11a107f6055801f006203cc07d81c109661e9a090c1fd005a048412780330b2e007c2ce914683fb04842ce8409003e009c018890d129620e40db81ab037a22bc0a7887d012a02040a5c15f19f10486055814b03fa048413481c3107109a61c98395005a02ac1d1801f006225844a888af0d961b444b48965258e19ec382892b0d4a104432280fa83fb052c055826911f207f41ba896112a21b2c368896904de2592134c8db04ee0dd4134427782960e8c13b422582061ef20a5c14b005a093a0a5c02d081200c41a0834706660d240a985fd072602ac1d1801f0062052c05583a3003e00c429981c10d8603cc20888d911aa1b1446e414b82962474208414b91b2235436888c682430d1c1a581bb12c225943688950818b143444d40b3803e00c407984b101f500b601682f3044a052c19c80aa805b03141798225029602ac1d483a7005a0ccc35c8563125e0e62016c121018a0bcc11280b3029602ac016839983fa0d761ae839914da1b1453443998d961b44552435d953a2a843638a6283fb009c20081c303f900b647c8409005a009c70c92ab0c720d72090c0c5062a0bcc11280b3008e052c055840b08120e9c013834106620d0c35c8399067223e41359275059e04844d0866b0d1a386427b92ab0322070c22e89650da2153627488d488bb23cc46389c50aaa223a19cc3a304da229c4c7898b107e1b440e1897e818b052c17980b3008e031419c8399881610241d382cb06f20dcc34689a086730ce405980c50baa052c46d83a304e209da19cc14b11b60ce2062c0c504420ea41d2814b11b6162411285a4867350c447c42f3844a02cc023814b018a08841d483a3074a17642e983991b0e520c6ff8bc711b652ea112c0b3008e052c1d1865705ea08942ec8bc7249a23e413bc8a7127908960598657008e089433389ec844b02cc0a5859708160fe42f484090746009c19c83330d1a099470c92ab04da229c41f40b38b7e0e8c20080b325361aaa059c40b07f208942f0856304ee052c32b85e7081210044f68339062a0d041a38333142a1a3417980b3037a12cc33040b38166007c01883a501e62ae425c8513038e1174246c3a308210bce1a084b505e50ce617a840b08122104579839685e70d1c0e181af10de210c412882b067220ba13bc40b07f208942f085630ace052c17980ab0f4e123443f81c104ed123620583f90bce0d1c1a080ab0f4e07040d78a951356226446888fd0673040c14c42f382960bcc174839504ef02ac3d38409003e00c40dd81af029e22b2112c95d02960e8c1a4822505ea493447c88a7130d08960a5834911b6031411085dd07520e942c485a0840b1914244414b816627dc06280b3040a27ec172864f0156123411285bf0bb217544ff89ef02961b4431388e913d60ce422a91f527b627cc343850b041a14dc4dd89e70a9a0a0c13b43398746009c200873912e50816102848d04920c5405980c50b7e02ac1d286570b02011c2ec85d50bf616444ff89ef13be27cc10685370c6618bc2a689970f960ce41a68bcd22ae05ec4dd88bb26e62d041e188e90a26279a319c3a3074a0b5c31981e5205640b41ee8dec8b0302cc4fb448d8166251a102c0b3040a251a1ccc033003e4772102c205049509de1b487cf02121d6a102c0b3073227fc10280c50b7e02ac20583f9004e10040ee81fb13de178407f87d10e6e16044b98849091a27ec368931d13d601f4228937d04ed1236205839907f208140fd85e10b2212322c0c455091b02cc10281fb13de03140ee85bf01fe1f2c8ab89f326e61efc40087d10e6e0e644ff862f08160fe42f085fb091a160439189fa8b03277c1ee83c325c6279c1719386891b02cc1cc89ff01561a640a3445587520e94530439981661f1a102c0c504420814125437d82823fa2169ca130b2e21d207ec749143502ce06280fd0b7e02ac059875306fa205c2c8859705a60e2e1c08aa50d9e29a21c0c6d50d9229b2169c381035a0b4a1c0c86f0d9221ca169c38b05ba08841d1801f004e0b4c4378aa514362a2448281bf0ca2083445080950102040c6ca93d085a70e2c16e82210746007c01386c910e6287c5468a81121206fc329820d0c5e14dc45280950a9a020408187bf1b2a1b7a059c0c501fa0884055840b08120fe41d483a3003e0e9c01380310166178454a88670ac61b544978a1314be273c0dc81ad037e23440a788fd113202540a080811d8d02ce35780c501560e3413a80fd071208841d183a50bf611542c885970d720b4c29186d5131e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c4478827147a24bc2c882df124a195408389c514b2083408d828306c2454a090c0d9064e055c00f8031135e03cc16a93e90e9605ec5a081a9120103ae09083510156050c36980eb094626bc2588a49113a041c14c435181561b4c13bc4eb146104860b2812105e60c9c05584e70b2216742cb86950d2613ac4ce8a29123e289c16a93e90a6e07943bc875084d300b405586271446165c11cc3ad14a906d653a83ad145904860ab82f30cae02ac20583f908020a24320810f0ed627b450a86570d2a13ac0af8a2d1f26165c60340eb87460e9c33140e181c2267406d888a805b02ac1d1802d036a0d441cc8753019a03ac34a8aa481d700b405581b506a20e643a983a3019a03ac0ab82770472102401883a50d9226cc09088a101b63ed4246814f030a1894790412184d202ac0da8351024212d41c0439986a2048401680ab074627fc2b189f687030e2c50189ff0d8e27aa1bec54f13ed0d46134863b04ee03ac0ab802d08160fe41d184010d5a1a9450a841084ef08e413480eb02ae007c01880fa847309a40758157024200b40558409074600c411c86a702a61ab41a7841106fa09dc4a386cf12a109de00f8031096a09da11cc351015606d411c82690ea6167446285910746007c01383a5154a286c54486cf14d212d4254809501fa450c5264351805a0e8c05581b504721d4c066840b081209a432b82890c8227b434680eb064e0e0489d830706a108e61348657051219044f681b501d6055c090802d0156102c1fc83a30802280c4ff86c713d627dc1a880cd142a1a5c89d41b584d203ac0ab812108120ea41d38031073206d44ff82390c8224bc0a9835109d227aa07dd3ed01f508e60908399036a27fc13480eb02ae00b405583a907460e9c9438359125e18fc11c439984d200b42c041b584d203ac01683a3073212cc0da85d5019a139e2758a2c836b03ac0ab801f036a00c41348399096603ec51a84e714d203142464399873203ac0ab81b5003e00c4079802d074617540668fbb1356036c44c45d58d2a02aa1ccc0eb02ae06d400f803101e604841d188a11366036c1918fa906b2226c495848c836b09a40758157005a02ac20483a90746007c1d3802700620e94320892f02a60d44313859d0b220e6404a841101ea12942ea88a1149a286c49a81b515110e660758269005a02ac25984ad0baa0e62388c4e714d1189e54a86d514bd175636a85d5147a282c1e18a5886a309a40758157003e00c425a84af01ea1232187c627139909a6090830f015609a41a889fe8dbf12c4443430f81d6055c0558269028618cc06287310dbe09a4075815702420d6418746df81d6055c0558269028618cc0628121005a1234154830f06b60a94126431989d62142187c0eb02ae02ac13481430c66031499783a3061e1b4c4e9831912010c3e1d189d706322412154c3a9074e0c3c154892e818b10240188153018a053a319c8170da61b3455242698c6609a4016812101561ab41a7837d0d9a251a1bec2890c8e23041a7896884d309a41be46b98cb219ec02389ec84d303ac0ab801f006203ec3228121005a02ac35280b30cf6189c13489ea86fb03ac090802d07460e9c1be899705b618b435683151c8620048ae8c6f040a278a1bec0ab0d9a03ac1d18411005a1ab40758157081200c40a98305067a24ac963896886330c641be46a78c8e1a0419d86a68c6702ac075812113f618cc0ab802d07460e9c35686b90c8a122438880b28d7300b435680eb0dbe1a0435c8711869e258235cc157003e00c407d86b88dbf00b435680eb02ae007c01886a50c8e03ec35c833d12c11ae61d18157081200c40a984108c67189c53186590cf618cc02389ed0c8a139c518463994be18ce36b8a908c4f189c53686cd14c5189e36b86cf1541153e54c86cf14bd0a5e52a86d714f109a63658a0281d709a40758121052e27fc01686ad06a6251a14bc3a3015600b414b8627250e04842a7855513de18e448c81e50c6518e62ce89f68c67251c1a68996852f02ac01683a30d1e048414b80ab005a0e8c31992870c6f00cc00f85970b3a4a5a319c12113ed03ae13480ab01d61b543198a5f0372219a319c3a3015600b42b180ea8c4f1a5481845d587460e9434a90828b430f0c2548a408a9f02ac347812106a300b41d182978ac61f020dac081228503ae13480eb052e00b4356835306a20c54055896112821b5c366895112d243448a888e10c8a253450081b510f90a5e0758269052e02aa18bc9450b950a5e18b87a881d709a414b85a101d6153c1a690568a9f03ac2ea89b3005a155453e8637126a07942a780ab08120e8c20084b514d212b4293902f033a14622a7c3a3074e22842a784a50c7e122452680d9020e03f48a7454f91420e8c00f8031146a153c45a455587520e8c2aa40eb81d617762cb8a9481d700cc00f80eb040617562ce8a9481d707741a681f50ed603ac49a80d911420b7454a859101fa2a2408c871125c5168614b89648aab18f42bb429784d200b4356863b0d4a1a041a883530aaa16842ea895506a20d4c4a0835106a618ec2d0831505aa18dc2ee895d128616744869483052e16cc3a585c702f61f847179101260917761d180cd12b91756134802d0d5a0d4c31d86a50cf625a22d0c3a9074615dc2cd91d88aab18ec01686a50d5a0d4c33d80ab0d9e) (ReplayFast.packedGroup 6 0xd407784af13c613ac45d40fb81de03ec0dd84af03860c6441540fb81de03f420483a708020e9407d82c905820de41bb8373041e0e4c53689db1212147432084a1136e294418f907281f703bc17a8397003e00c40be81fd068e0dbc07d834701de0bcc15684e909ca230a156c03101fa00cc00f802714da099442b41fd81de07f40b8895105e613944a641fd92a213a4457417d92ba03bc17a8397068e0dbc0fe82f3224e23420bdc699251d03be055817b0da203f401a817d140627ac0778531113503be055817b0da200d40be89eb01de06b442440ef806a05f4055817b0da227ac077829983722122077c03511d226ec33980ab0da227ac45d860106061d9c27589e30dbe0da414180fd006a280c0778cca82fb02ac0bd86d101fa00cc00f8027006205f41ae87a710ae09944a8417d81561b441408157081200c40d781c30382053c4178873104a0a640be88448533040c339832111060aaa140c2810376070c41542818066007c0138031118e06dc42b426986e60ba4198839682f703f401a89fb15420de40bd82e9072e21ac1a188d5038613a4531417b935e00d44fd817b06520a620bdc03513f626bc134817b0502227440f80db053323540db886a8503298c01a89fb036615320bec37912c505ee01a89fb01fa2a841bc840900621d2c0bd817d113a069c0d98901029e23545a0896313a505f607e8aa1074a05f408181071202144c524417d806a27ec4d7886b036e0a6446a40fd806a02ac35780fd06ba05f436289fb04d3070c435420f881610241658373117905f607e803513fe02ac357835d038621ba07ec6af015605f407e820f04d212bc144828084d302ac07e820f095e28b401689ab095212d45228a13113206d416c859b0b1a24b4541808107861baa107ca950d8e297a07ec597041e29f4357802d0812007c0138401074a286c1d68a35055a16442ce84b3094a29a45448935012a03f4526851709f60f0c77f420f8b2e011c0be86af01561b1c1078a55095e0a0425a8597134a28342578a27003e009c01883a5112603e406f85910b3a29c404a89270102168475b420f81561b1c35786510812007c0138401074a083c13482ad144612cc252888f0b3a28f428b8591124a02540838a5901020b8c1e1820d26e6366c77f87d90d6a1d82156c04702fa1abc2578281096a12bc4ce82ad03ca0aca156c4af095228842cb82ad0567167448f42ad911600cc00f8027074a08840408203012a3b5c1e18591145109a650584af1409083e05586c7008e05f417a86af005a11c41d68a0b0b22283c1408999041e12a4503420f81561b1c01683ad141618bc336846104d2083c0e088888503195c2058409003e00c425a864113da1a3419881bb01ea1daa134c5370ca21f643038bb905020a0c4bb8999137a0cc4926420f8e2a0fd20bec6af006a00b40558381095e27dc4f1859713de03ae1d689de806b00b40558389006a1abc36483810c661d4c2578597143628d41d68a7c806b00d455280ab01d6050c1c48a9d05c205f453e8875153a00b41d68a3520c21ffc405912d265e241493889d7041e128c526420f8c9e04249ba80ab07520e941048589111a083c1e182b3092613dc9ed417d857602ac1c480eb006a2a943e0858b111a050c54e82e104d222541568875070647d4361932f0d0e13dc285890513ae29341b18283078604240be42bb81560e240758269112a09d415942ad841a082c4468455056509a605585990f8103ae01a85dd006a00b40558a7d01d609a431342a9a2ae1ff2134ca1b075a12bc51a40eb806a2a942c88a8914fa00b41d483a70b3a24d450d83ad146a18fc49789d7041a194c1b082830966228416f8081094a293408391531039031631f82ac806b02ac1d483a50daa031407580350552231c1c58627219647d42cb8a590c161a1c52a859d138a249418d82dd041a282c13484b3111e020415889a3055b0bbc07882ad0c6e0aba154c035018a03ac01684af05520aec22a812109520e0c8fa932f0d8619ac34384f7096a167416981a906c60d4448f8a291116288419389be86a30eb44938a71112629044e4832785ba083408383c3050605f2169c91b140a28344448a07137a283c16e820d0c62041c32a846105060d8487742bb855200b415ac1b514250aa6055838907520e9c2cd863d0b1a12d42cb8753145a24b444c8a83095224bc16e8653041a29144e78461020e0a0c1b082b50f5e12441e182d28243287c54083ad147100d606280eb01561b5401a862712fe167413a8924806b031401a80eb130e12bc516812114ea166c13a892c824300b41d68a12806b0314075802d0066007c0138031024222fc2cb8035075a12bc461427792aa0eb44a641a991ee0eb44754121837220fc06280eb0372167413a883281d702ac36980eb11a903be10480ab07520e942c4888d041e083415988f1112903ae05586d3028606e443540c581561b54369801f0062055c19380eb01b20d440a18633018a03bc079889d05520b7c4e9812105762402090c10316821c3c3b340ef81561b541a881430c660e2406c83270da606a4480827706c603bc25389af0242292414082d527d2274c32a81090e961a1c44d91590e4247d427b818104ba0aca1a8c351096612d41348a0a86a303640ab80ab0752007c1d3803124a203d425784a50716)) (q (ReplayFast.packedGroup 6 0x128c1b182d7016603bc20480ab10e206b429885610646164c17083df07b64004850877b101d0c8e0778323004e10042d2845526fa031a1b1c0ef037a0c8c0a1817d0c8a0e8c1d3848901de0d8c47c80c686c703bc00f8031089e0d8a1b9c50d15310c8e059832306e60e2e18780aa86e703bc0de814302fa19141d383a3091205f400f8027012a08dc6c380ef00620d8e0db80f2864701f416b814302fa191401980b301de0e8c1d380270912128c25880d90e6a0dcc2c980ab03860b861c582e1154222745248a8706c6041c1e18537023a1c2c8ab912d0afa1acc24942e18c520b84366866514a20c8c452438b93f6279c443810705ce22e44594373816603bc1aec1c310e202aa16bc0b314f20b5c05543239012041c49f811c85af2a0436686cb13de139c52a42b185ae0ac2177c2ef14da0d7448442ef85de23cc27d88ee85df14042828a3c85b72a04520850511ed0a5613187a484cb1314a1e41bf875a28820bec0b301f9050e01980b3024205f40778143020a02ac36581c301d5050e36680aa8167050c059822a833725c4a024143828606fc059c19b0286196420583f907460e9c33d82db04ca0a5432293310d5202cc24442958336050c15a426584ca0e240a1854d0155099632c867b05b6050c132829513550b6e1d483a70ac50a560cd814300660a5424881b4852b0b6c316861105820adc0a1803301560a541cb834912b9066e0a1865901de066c33d837307160adc160826513560b6c17789f7072e06f41a583151132126446842ef8336050c1c48373058219ec05586c10a62153214ac2c10cf60e8c1d3854d0d82434428584f711d2279c0848665052a1ffc40489e3225a24fc249848909620f6c06c811d110d09960a18a908457139c01a408d811a4eda0dfc7a70155066e01a814301de02ac0e187a68287050c0cd804706e606fa0cdc143018a03bc132819b12c906fe0778265018a25920cdc0ef028609940238033092209da0a1c047006603bc0a18451006a2304248837321a206a40be8105033608ac4a6419b8066066c07783ad0b4228040df85d48337191c17783ad133a0c8c0cd894c85df1684191895503370bbc0cd4297a51a1f7c9f9419b91860eb44654143808e050c1b980348287050c019804713de0eb40cd89e28287011c01980ab028623042488643052e0eb451186d714610dce32188c08337124401a40339426011c019837303360fd4289803487eb0dcc01989df14160fd450b419b93be282c50f86cf015500ce1b980ef0a4200cc0de8a13008e2304322863b098100ce290837314160ea401983a7143e284c02380ab0d96285c32b859d05ea165c31d85910c461a040cd8345230626420cdc9bd141a246c019801f1332080c0f2819b0692252a0cdca0f143e03bc019801f004e00c40db924d033625dc18e85ef204d17763398361104514860628a1a86e70dcc50944e7838603ba1b9c0ef08a2031450d894b045717642fe417d86e628c2077c8670456139c077885110ce011c0be86451182148460080aa89cf12bc2734373942e0eb453c40ef88e200b411585dd096a0dcc07745dd84561774254860106e611c4290802d0156217409083ad0d9a285a300c22b02fa0e9c1d2867b12cd0dce29080ab17ca219c0be864306e51776238886709ce12f22eac889075a224a2d0c6430c8e26922c0c34f230502ce4be80b28aef0f0c77e45638512191c31143f58dae02aa115c22b01550d961b2836113b50d0e1d483a30ba615da115c22b07ea21241a188588a9b18e44fb43f582fa18ec1fa88588a4308ac42443f5845621240be86cf10ce0dce35c887286871b5c43542e98bf61ab2172c9e709f6280a15dc3f5127108ae15d854d05d20e5c0be854d05d20d0c43982bb04562144172882b08120e9c20083a505920ddc290882f09420dcc42a454d82fa08ac428864505ca153215dc2bb02f9156e1a2854d8746007c1d38031123a12222a3c0f3091114362868a5e8a2718ec46042e585ca219a248c645118112361ed8f0685cb05f41a59183107108ae0be919f04550aee1a48838845721cc43384710a262164248817d07520e8c273886b05ca123432185d30aee162c0ee884d10c20aec10688070e6608ac0408546891b11c4246454783822092273c4e70059144e01680ab0d9621ac43384e78b2e03ba248c4711066219c2cc848d81de00b21fac3f50a02237a1fac4f709f60434490439989ba1d721c5c3a9074e0a2432543818116422a1b9c505266d04361d383a5021a12821b1c2e705be27ea01ac035018a27fa07ec0c501fa2a921aec4fd14a10d4601f935286870de43824331873a1882194c65f0fa507fe2fd81fe864f1964302432187124922176c6c705d90c662ad923885df0d4c8c142dd8ada4522169c43307a50aee3158722856710dc97842ad80f244aa062c68f01890a662d68546847301047354231a8b61ed20aec41f22d505260ae8148841f0e743c1417d818a21ba07dc60b091103be42e884d075a2142075c2391445031601a80fb02fa27ac06284e91175031601a80fb01de27dc2cb89ef005a083c06280ea841f00d407780fb13ee083c2cb89ef005a12cc075420f932e27dc2cb89ef005a221c10780eb81d6278a107c59713de0e8c1d3863f091216744ef80d9123207f6040823082fb00d407d829901f6) (q (ReplayFast.packedGroup 6 0x8ac8d9822b0686481402892bf0de61bfc1d2920d143a3e021a1cb6f083e4afc37a87a105e7417c78c422b845640cca5e8ed505e63e6c9658f4122161bfc3cf812920690bce20f91c126fe1bcc29286ff205e442c9258f4084570bcc1158343083e38cc1d486031dba4084758944326fd0d0ea5e8343240a3d2488586ff0f3e04a482843439d3a3b7488590210e024e24758422b845638cca5e841f06ba0d0c4d6422b87ba08ac7a643dd883e442c131870129621bd44168449014613a4a1442f3883e100482782f320420f747d2884b0a56414a200d4bd1dbe38cc19c8f4a87f31a74a52895887eb3d0495f86f50f42417c7b3432f8dea0cba1e2c6f50f424814719905f1f050ea601c80411dba408475843a7873a0e621d2d2bf0df61bcc20f8043235e0e7445183998b660e6489843a382d251aa1c5c04326e10df6241813286e7146425f8667064d0bbe29584490f422e7c177848e86d747948e14365818e00e41ee841f28ee1114291921b22f90d8e292884e86bb15cc7708541173d0d0e0208eb08673019c2d9841f22ce2a7c50e84dd10610cbe3d084490a563bea191c4c50a4a2a3c9bd431da2de03da187d3831f6505862688276822f058408b4303849245da179d033240a3b7a177c5410c3d0b967a4808b20610ac615880e885c3194c32a83c485b711c41f242bb84b64a0215ac01b25390a261498699065d0a1e02c88d2850b4ea413d42178a56490200fc01f042d042e00f810a8507007c49b4281803e19f213bc01f082501ee4ca807b0de508ae9bb87dd0251082e021833483fb20b489884e3224906fe12485e2836b442c0bf870083531e840bfc6f50e76290a0bcc9dd0891050e23b84ee824303a400490f8823b1fa49f841178b72132c17f871f066104360b4915a820f159c5ed410582d6232207ec5b904b61e548c340f5850a0a1c36d40ef8c9a0bac15740e182f210bc0af8a3e81b300fc1da40cfa6fe0fac98440c5961a2b0c18e8b068167007c8998d010d8102ae16f840722c500d62a084f3006711c4964403184365022016c34d0ed5009e32e84b6803f00b400f80350062009c00f83f90802114c0674031806212bc0594031803e031451a80ef045606dc0184027804e03bc2048117018a007c4b240318e222362013c0fd003f02cc00f80270b2e00c4019863b01ea0ba49b6834b068a0b8413b402780620fe42009138803f18ec07a915101c203d4055801f06fa12d425784a900660ad42c6859b0aaa077406c89f70ca20d944e78899148a2a0c4968283004d036650189db14a2229449c8a8d06ca0a0c32a802781020b7c083820d0ad64b8a00fc0ab01c200c4077801f004e11442ce85970066041425984a505e6025406c810d14062a04452893903fa1d5c2c08968821b102420085170ca204344e289eb147a223c492828306d6020416f8107023a1c2c8ac820b041a25fc22a8a58821b0e943678919110e279c17280811dfe16441e189f2820b041401940f5806214d4018840125850386145868101c103ae4c693eb0605038632b863b13d9037631d86a48063050c059803301de0e940da80e10a6212d425781ad09520c3c01885970352048416d8505037d00c601883a50066037400f80b3095e03d4298830f288a0ad42cd8a99113224b451686b301020a9a070c409006202cc31d865702fe27b434083a5006606d406e8153288a03bc1d1801f05120c3c075837d0a9e06f40d582ef094a03d44cd810d01c2149c4e28a6d11e61acc0a08cb31d5d04360778a4b0502140446e40eb80660e94187944501ba02cc077859d0b2e164408681ab05de12940d481210a0203aa086c10d039212b4177410d81de069408682bb111e28f44e28a59124a29b404082e30caa041c40e828306d608348a942bb874a14a415d82e50d9e22945288a8d010215da144c0b3006603bc204840112da147425281ab06fa165c08241b58166007c013813b012a16742cd81b5016612bc15a41b58166007c013813b012a1674077863b0cae05fc4f686810cd6037411b80ab06fa06ac6c3845c83371a84125417f806603bc1d2819b017e011c16182c104e252ac4c341438166033c31d88c1058209ba06ec0b3019e18ec01980ef003e009c1d281b7036206e405580dd0b36165c04a837d0336230206ec0ab01de06e40cf81b1036e02cc067863b0066102400f802708020e9406e80950336230428e830f05de1294082c0eb0286041206ec0ab016618ec0198409080216741be88c105824b1c28c84a50369033e01a8409006203bc0db81ab029e070c0de80b30cae00cc1d483a3074e009c20083a5018a03f446c8a69120a0de419182890c8224bc4eb814101ba12940678a4d0a3213f418740dd818a228446c801f006203d451a80dd02fd0c8e53488d90166007c01880f305e60ce2187c30f07b20f7c77f430f891a4272170c3a3003e0e9c01884b30a8d050e3678120816702cc07780ab028621c40e183728287050c05980fd0c8602ac2e983430b320c8c170830f01de007c0138cef23250c8e0a180b301fa190c2e98599068602ac0778451061e0b86356936d068a476216bc26302fb011492a414382fa050c05980ef07f2100416b835d08a50b5e0778451015603f4187864505d20d2c2ad417d81660d8c1c58143074605f432283a7091203641d280330962) (ReplayFast.packedGroup 6 0x419c3f98f50805b0ff42f1826d0ace18fc0df82ad0632192c063802d0617117c32a81f506490c268608f85213613ec78c402d818e09b4016889b0caa15f4715859506360f3c99984a9166900b6063857d0cae19a403b8309096612bc0e7831f01e200b2184c0c70afa199c32b83fb0612188c24b846e8613031c2be83fd07f61a34184830b0c6604c40e684a9079e1654136865595b62c4c13a8afc8c97013c11b907b2521191e0928f790d3e423a321c69f1eed190685d8f790fe6423a192c325168d0c7e18f8b3487a312a41e8463f87ee387a192cb13064a2c1a25dc1b1037212ea31ec495060111b659a8b450d962d22180c43d060107e600d846c826b04d40fc4507885a141a31cc6550f550a66329829883df148c0f7463782d21a2220fc41f213a10bc7b446339f1205cc5614631818e2ba2315c15f02ca3e32306c60d0c2e1aa2180c191060118a60278a8522790c7e999838d063e353444d86c71a9d1886314840b0c4118a62059318863f0e3418f46278cb21a14311846b08ce12f2236c46d021518860a68f888217042c25045ff899e17fa30fcca70d8e1b446544607a3523bd2302cb152896377436b8b4a860704c418146038a4e4222300c185029d17be6b68d6b0d92350a2eac6d5168d01de03b928905a1174e00d94068b432c4c2c0cb450d9a2d222becb47168a1b4c589431f9a4a345c18f8d4c8aef303c60686c5181505e60a385b504fa10840bc456b98122ef413a8bde8ac7329c6bb8c9a870b0e14059455da616156e64a930f187515560298203005e1e222a7cc7d1a8e35bc3648d448a9b3464642827519e50c6e5818b0906360c94580454782d2051a29bcd6d1ad21b346a1452184b23d1a27ec4fd1919144e1c292c68a1b074c12c91f28a17278437c91010df6241c27984ef0daa466a282cbc10daa2eea27ecc9d0d92327a27dc42506c700e41ef8362842f106410b84d723f113c62ae881a89cf417c84340df8e56037c0f444b784421c0a258d27d1ec1124e34c8c2a8923109478e448f898a149c95b446383ae3c9222ec4c5256d11560b49240889f14942628a9326f5107e21084251ed5048e02982a502e2048c98b43f9871a0a221ecc4cb02be4d821e2c6cd18710e9e23b8f24873319148f286810e790df60988364865751ac3b7832a86cf4a443b5934686cb0924181802f1bcd0d0e0c28104867305948ff432f85fe0caa07dc61901f50ad60ba8104842f02749368276832f008c0a6412fa17a17b480c4125a97a065c097948b0249075688183f8824b0e7420f81d503fa1e84092839d083e07540fe87a10df6228c379839908910496092841f2382417c76041fd8dea07f405141d5824a065c09791eb0ada15cc75e8f1502ca0f120dac131089d04be09781b51022055c053812508820d920dac12f032e049437891ff02d2057c0b28ee31d8e057475a412fa81a04bc0da8125083e11041e081691dc62ec422e803906c504be0928197281a06d40b2815702be07540298d8d297a04ba0ead4bd1d6906d6a0694bd024a107c19780a2825f014c7508d991d8e026c0c2922701a207542018eef024604bc00fc01f0539057609881d4824b085c0ae85bf032e08dc02781b5025a0ad404a856d150a049465842b5832e08dc381812d02ba50340cb85b3056a25647a78303854a05c498c41f9890625d4248889703f20ad214fc23702760a7c15a8eee836b0c0c0b28217032e06d4181856d149e0fec11b8157286604ec88f82b51962057c0b48a851e364c3478f4303883e057405186f50f42112437d88a3074e1bca0dac1b5042f0ce40ae41b5a81a06d40cb943302ca3c820dad1ff032e107c1b383d928663c8402082171ecd05760cb83430ada15cc0cb815d06fa0c0ca1981b502ca3ca21a1c15d06fa01f40cb81dd083e0e74a06846306b90c0e22a837c82bb123c0ae837d032e08dc2b3830306860f6422a85b9073a0e9422e445580fa065c1e2c1dd083e0e741aec5b904b6028c37d86f30dea241c3f786e30eba1e8413c93bb04f64fc42fb92dd26d64b8c36784f91cae1cba1a1c41f0e8905760cb91eb02ba05940ae837d032e159c11b839d02d250342088fa9049216e4910835d12563ee20aec19723d60df40ae83c50082027c37986f50f421bfc1be910b26f60d0a1e2c15d073a16e48ff835d1e42492c7dc437d892611542478197078a12641be947c878b124c1e28455091e107c0b282592962417c7ec4499826a113a249d1ff078b115424781970ada15cc0cb841f092601040b283c5013d124ea198f288923120c09a80f6891f47ac0cb40b9a4fe02e2246c16323fd0a7e11b804f0276447c989806d072a0a7c1e44455a81a115484b446382d205940af83b91f76114c7fd4455832e159ca06823708aa47fc0b4816520ba0c0c7de445d82d205940af85b512b63ea222ac19728663d92229c12d03a911460ab817109e21a641dc410788c6041a227c483287111160b880f6875f0a940b8931901ee00bc23883af17b50c1e0b6830702a1104e29890590775102e00d933e82c316f40b044098b724ff2203cf9b1fbe17b481744019d6248147d143dd9db6481482443a98a563c62115c5252125065e20f822b07b2065a1d2d303255d0d764c093c2868704a484a924b1ecd08ae11591b30686107c11592bf0dea1e8482f909a8687)))) (q (q (ReplayFast.packedGroup 6 0xac19d80eb240a21b42df8049024a06bc3598b49037206b40638c390056159420c8323238615cc18f84a3077617949a5801b067a053431541af824a00ac19d80eb0aca4814436868f084214a42df804923d60b648e1857323ee128c257859f0626006c9a5865b0b060e6406381af0b4103ae19d886d005614a46b686b3166a04943588a5b240a108406380eb083247ac8e182d923ae10ec14040eb81d647ac8e182d9094a4d2a16ccced207903ae18a8d69005a0d2c1a28337035606f46138d1d1a5a31a45c780db05b218b4075433b805652bc2df8049063e52bc2d5852914ba0e92191c02b0aca18348e184a3095e167c2d4934b0c290c7e2b291c3095e479c32d859e863743cc43694ae86270c8c165c16522890a1612d817f1431095e1eb8e5c837f43cc35e868504ed00c63d1879f0fde1e64283402b806200ac12b8285211242cc02281bf0b6a05a41c689f1014906fe859818502da06fc78390650806489c2378fc905fa470487392dc837f42cc12d817f21c61d0c820856704f209240df8221256a0cea15ac42303810a160158031050a424c0d4831284af00c401582572112402c99a82b50b6a052485942b587360114859815f0b72096c05286fb0de6241c371875d28321dec820824919722f2c9ed81a319ce0b2c66e4257806200ac12b933701461bd43d0831302520ad2189d37920bd095e015803104ae0a1602280a10df61bd448387ef0f420ad421185b904b60a149b542cb8d9e09ea15ac52b20be112c18d83df25963c4212bd379212614ac7fc812926fe057c3d08fb90dea05c430380bf158503f6262839b085a03f2018c08f006109060af8ff6845b05fc3f441d3a856051a05ac0bf28a5023e2dc825b02fe335a043c0bf0d864f6c0c780b48063023c018831f028d00c604783c5011e00ac0e99045211a13140188f0b256e4b2c7e64031808a089c4f092b70df61bdc7e6872d0dde05c4098803108e2012c07b808705224ce2018d2232142332421d8075256e3f34285815f201e0d0c018922e83a7023c1e2808f0056423426282490ace06fc95a868f008a4adc9b38fcd02be489c807408f8056023c2108529045a14a421081d2845b41741c684490f421e8c37a890713c2470413e8ef9096e3ef2047c4210a5233b401585290842023c0e9c045235d023e81984490f421bd40929085087601d41248e470b7e01249bf8fbd054a278477c80bf011e27e411688e2815f33a4869402b859600ac8598f730fe64222015c2cb015e1acc21681d30056089612d85b9044a5062015c7f31b8200ac7a241d3815e10b435982cb0b7e1aac7af802b04ae40b2057c2cb1ce23ddc0159045211a4afc37986ff0df61b8c1e284c5256e3f3421781d304b2090492980af05fa0ad4807430984da2bf2165c5bf009200ac165830906260f441bb443f8a5633b21e8d41b02510dde3f98f468627412c1c58f7c861316fc024802b05960c240bcc39b02f10c26210852919da10842948f4b09f601149bf8edf024a49047d2903d02be07c47f242cb8b7e0124015852b26f211243d086f505964afc81742cb8a5616fc024802b055a4de422487a30fde229c2dc9186855b3d941c5903284cf115c4f042578b72099c12b8225a74a17da0e0c52b08a9061e9549103074505e62dc83a482a3132c88240d5991e38a465240c98a4a3dfa062cb59175a306c1128bec805703140158e2480db16ec2c4402d8a6e00b436b86cf1afd00b629b8d4f0d96352a015c0c5005a00ac0de80c9046e4a44083806c819300ac0de802d018a266c2b38237196100ae062804f005a00ac096815101aa01b631d86a90c2e013c2b382370192388c036884682a305c412486a105960d92015c0c501aa0314027802d0c76159c11b8101049217442ef876b0d52080c33f802b04ee4a7c21f4101846e18a206ac2372521031601685670c62092406291eb04da031c18480c710da035423685a1037606bc0808ac311924cdc5a486b31fe1035613680c70d1e18ec35486810cfe51b41898b3f15fa2c7c45383df075a4e5c1568b26818b00b431882490ace47ac13680c70612031c43680d508da16042d08523037606bc0e0899b02022b0c3108221018a05e206ac0c712be09b443681dd0c761dac35484890d0219fc06a82f5072e0ddc0c38151037606cc254852b07a20f12254cacd155e2c941128b04830f09b40b98f89156e2b0455e84a91575035632b863301aa061c103865489530eb4453421982da0862237c16d02a10c4e0a381690626027c37986ff266a4d9c29383c51e0e46847b943138072011477942cb854a0d5498c80f728ca0c4c23482cb0abd0cee0a781510676174a1e2c52721650c6e1f592b725fd0c2e61a83c518110ab62578b34805b47ac0df802d063611bc156830b04da070c254832504b61a6468444a98a561a646b5431b84da159c31f864b018e0c6c184c64106120f4612d8afc8637031c18d431fa11a4d8c859431b9c3209b459f8b4715fa2d2445386c50d8e2d1459a84af164e0eb458f430b8d322d1a016c1bf0636159c2f1826d0c7e06fc325802d018e178418585670c7e06fc2f1857d07a20c7c0fa865487a3195c20684af09520f44333802324890c6e18d846f8c8e0f3e7b890af0fe6421a18dc31b05590c96850864321190c6e1c686991a990ab60a3812520aa) (ReplayFast.packedGroup 6 0x21a05ac25324fa02d418f4253824a3d74815924b008633ac84042418276029c2128253009e0a5c12042538646029c129927d067640cc2948d66810f3d7405f924b2102021c8c09084863f3d047b08313808633aa129c425014e090609283a482a302b40a880da82b3094c3568ce482a3011419a413382ca1a548e082390df20fcc95340db8482036c1c08f7481b7090413980ad01b60134099831f242202fc18940db815a036c0ac808b2496180c7db8ff70d2a05420accf5f1e4a3cdc0ac83a70d2a132c25540db827602b40b6835f011602fc7db80db28590d7e6e08dc31ebe118c2a4829f1e890c7e05681330626022c9258ff720fe422434a815f28021ec2189cf5f1e6e011434a815f126616b47bb41338bda271c09984531ebe3dcc23885ab1e8909ce0568147071a02b40a386970d5a339412985470d2e04ec1af8486848302b4189927d0482422c247804524fa42c40f8831e84830c4c056824124fa04ec34a8273008226541f9861507e6470437c91010ba509ce1cc860684830c4c0f8945f0442029c13986210146152c1204621a4fa074c37943138c4202b434a831281b71a5406d462d86be2d1a06dc62d0692266c5b68bcb01b63312316cb9719ca30dc06d83411a411886845869f213d185630191048c0f3edc7cf85491421123e84590b1091e3f2a2fac4c521a9178e1028645237116ee1268ce48b57152457a435f86be30da056c5ab015a16ec2ef8051024a492c09d927d23d63dc48578095207d177e925927d079f04941e7409584c64afc88986f304421bfc04a805921f117461ca839305a116ee2d58125015a51d42d580ad024a492c93e8f71084a00122d5c0ad24963de409090ba8b4304848464507886210a47b444fb82da072a276c5ad20ed0a567e68fc11e4a0b5c7db41e59f923edc7cf842d073650f20bcc42528d1048613184310b7205fc3bf8701000102b6086920502f20434037813b223e16fc0568049023e02be1eb80ae823f047c06490951ece16ac81a40c9808a0a54276904d1faa3dfc95f80c902ca11dc0eb86f30dee079437f8709024113b6276918f1f4d13b62118506852b43048c78fda823f517c0f88221023e03248268f4d052a3f9a064c42319da4314064411f9f0a4304829901d1dd64afa056d0bb216a39f473c80ad1ef202be05f80ae815b1314216908f008a0e6c037813b223e411c13192bf0de61bdc37f94710e1202b4808800903e213ec7e7845f023e11dc3f1444b82d219da0e9cf77201e51c4859417983a60494854908702f242ba0e9c77b2146423c1ce90b5217613140e9844b1f9e13ec80891fb1ef250cc27644fb9cf239f414f84eda87a411a225d0bb25960b5c7bc41d3808a0e740e94427826205c40e7441f8cb60f52031c9070fde1bfc03143f1973a2f242808bce874b00147ae4399809e0a5a18fcf5520190a5e11b8e2283fb16b414b410d873204340fe90988003000487c41fd83fa04341d2808b063e3e0c27d8f16874b07f408683a523c617421d2c10d01160c7c2dd81fd821a42e20fcc6ad168d042e26084bf08ca042a086c399063e07e41d2810d03fa108409284ed1de104361d281f907320c7c0fe8421024a1494262937b26fe33b48d7810d0f423ed4815803720aa1bd409682a528ca028c0af8ff4874b0e940fec54b0dfa1bcc045839b03f207f418f43a583f20e6418f907f084e13141ce908d0b5a3ebc3af86f30dc6290a0fec5b3098a4bec20f879c83f30c7c0fe844b07320c7c2ef83a50116152c37986f70df21e04880839b098a07e42178cd528e24fbc822900f0ba64a341f88fcc874b168481692bf0de6423405f83a48bbf478c22545038a0633522e9c16503ae11dc8e645a186ee3d7a285c16b038d0e662d0850b0732174609290ac8b4316841cc850b063e3d4c38b85ba8b7b1084292937b19da1e840bf904e8b773e0c82885ab8a4a359a2d0c399063e142c2d084211e2e51dc22445a18732149418f45039546140c3c24581a35e1e842b8c0072249142e18f839903fb10842928449235e1e8400381fc8a0f149467644ed807213a629291ae861f28cc1874399873242e225bcee71ee912a67198f7523fe11b60b4816502be0ee47e584532019115e26285b309da00349f7411d885a450408e410d82d215c4086445599ba313c2808ce687330e64225c31f1e1a278437d86f30dc642ec2d690e113010e962d68865130107e67a28f7703f24afa1ccce33063e3de41bbc42f00090dc61268cd883f310b4921402f805e07e219dcf610646424a18fd0bf216a0dc418f833b018e2c7c84a83df1e250cee18f808b21290c7e18f90b506e20cec6648587218215e41eb807508760ddc02b8a2b0e8e4c04a448221046a238c8cc825504f24f9ca23437788460ddc82685ad257e010c37d86f3132a228c3f784e9272a511c12a8e17119d0dde67691af00723b6a1b8d0bf216a0c7c05a833b9efe4304191c2730442098c3f285410b4615e4a2387e90fe21bd4383907c863f42d409290a8841b098ca2340638b5a098c21887e504e643e4551910b0f0a4eec2fa820d26e6018c1b887d68637093457443138b6644c412c9421132903ae293802b06360c7c189868f005603ac26285650ae644147e643138a4e00aca57831b01d60c4c18fc6b31ad90c4e7388e75035f16ec2de836a81d7)) (q (ReplayFast.packedGroup 6 0x5e60928f00807700f401d8f9a82b300f401d8fa28277108ca2c413582e20942096c65d083d047e2b294af0c7e32040d7411980ae15d41dd41058ad20eda080c16b0262158408281c7038a100c134946501ee005c9ea40cf96da33640408c728193049478140b58f4204a478240af88921e8437a847919f24902056d1c30aca52d203bc52309fd008621c87fb093614c464080790042064c9b28076804310e429887fb0936462400b8021113e3d5a04ac13d263d01be2989188809f172c2e3854107e627a41de404da34e47f2000c001240a02d2021c4cb02be4c1c9744031884205e2004cf7d06263e12000c0010086011c05780310002492c00492cb024a42047da842116e100c600082730012000492580690ee24b2c026918d00610136092847726fe170429590a8806304947e3843f1f390006004804f024a00047b28f5d084600c4790937f0a4a12c2018c423024a3d74026812d052e0fd2000c04f00121094018809500de04ec93e911f0002047a04ac1251f6a4f2c8434031809e0024026812d015a0a5c000909b012a40d2000c4250a56417c1568031000102b609281212109013e05691e3015a002402780c90a56040408c8477019d046697f8ced1e390406212937f0201032602780c900110406212927d023e14ac1c5905f1f4a00c47d040ad80120494027839b00fa02b40ee81011e463dbc0b2842306b9040609284250202059423b937f089e14ac2ef90a882031fcc7e240ad8012049402780ad023203262ef80c8810f018c050404f809e04b405a8107008a0024092804d0086021c05681f1253e49f42c9811f135214ac20e8ced1e5e4902056c1591ee1021e0048045010e49f49b8811e810f002409283cf0fe60402027c12d009a0024021804f03e24a7c14b85931352107493e811f008a14ac92081c119da3f72027c3cf0a56011468281251ea20ad47b7400984ca0024027924b2112023c846404f801216847af400984ca002492580bf00d25094909804f208242cc9148fc880cb1acc112404f8a4e131495b81e51f99002605a82650012159c11b804f253e18a41928249026a051a004c54b0df61b8c0048f4528323dda004c54b0df6241c3798265001249f403287f31f9a42cc1e2845c80cb49f40f8945f14e6074a004c54b0dee1c2437986ff0df61db4022807d015a021c14a847702ca075c1fc829f214243e4862800900ca0ac214fc2d70c85021e2a586f30dfe021c19240638df6018c3794265a11e190413282738086011c05742658c82492c1cd813b0ef646d485d90b504ca411a05ac5fd008502b681b8f4505ae4112021c0ad240a010a056c0b5008602b493e802a8003108c295838b02524dfc3d0879f080e1bd437f800108f1094e86680a2848318e41e6420b8082058c88640b58086481405a4135871a0a1205ac0ad016a010c015924b024a04d41058f5d1ede01142958423038249049bf8f5102be3c8c2298f34841702b405a8135084a04840929085008a14ac0e0924126fe419c0af8fc508a6401a09ac0b5024a02b4021802b249604d40accf4307a23dba09ac0b5015a0494090810082331094092852b26fe0e2c7ce4101871640f205ac043020202b4015924b016a37047af8dc31eee141c08c8f370bda3c940eb85410276447c11b829f06cd0466925880f1eed040602180ad0056492c05a8f4523663dda05ac043015a00ac090924b0649021e13190c921f240dc02c91112189010e05680b5010e010c080811924fa14ac38b81591ef610849bd84c526fe1e8479487b308a204d20acc051253e0884295842505c9046638b807d24fa14ac08c8d6719da108c7c041198b7a0f7205ac0b50202010c043846d02321c5c7ba8051253e06d41108fcb2382094c37d40b58202410c04380430e2e3dd4028929f0442431485b4043816a02b40218101010e38cc0928f6d084a14ac82f937f0f423f0c37a849927720ee205ac0ad008604040438e330169010e080909f0202021c25480428233040405683b90d5a1a641c6862c808704040439043008638cc25b4101815a1a540ac80870276046480284990202049409d80510416195c88f82370ada0a5c0128813252e0a7c3158c368417357409d8b97062a04941d5807d1afa082c6ba8ce503ba07ec46b8d2084170f8c459415984160564139808702760464080c2370ada04041a78cb084171a5405641598232021c09d83ab00fa2e5c6ae823714560f9ca448ca3094a1e4c1718d650e2a207208cc0871c6604ec08c80ad041609040378e2702b2476c24183f7112e163c1e9415982b212441774241824a3d0c21282ee82b304cc8e084710df6225c4518541239d04661b8831b010e04ec1d5807d07ce1e4c38a8119015a1a540ac813b00fa16ec120824d02ca2f2a120c3530696067c5b68c4f19a20e3c96f41198f261c5403e8119049a2db20a8d3fb0df5036e4538308810f021c06d80ad02a2013c1208125210649f494f90912866088421085291ec60b9622487a304a7241c9de4241810e022c0a8804f0276036c0568297008a04949b88f6c82a3021c06d80ad02a240c4092908324fa0c4c8484151810e022c06d80ad016a49f40a882e506263dea0a8d27d084a14ac6768449209200c482740b5824a3db41c5903a8063098c018408781b604940a880ad0276090405a804f052e) (q (ReplayFast.packedGroup 6 0x126c9d780170af20eeca4085f0825302045534127a4e602be00480390b7e11042fe8335021902260048071024e00240388089052a278437a87a10de61bfc01c84230b5a46849b58523025202ba058c0ed13c21bec45194290c5e1fbc4838125288e09e411180b0825336ec37990dd0df61fbc47d818903a605d43f540b181624dba093c039024a0cd484340af9ec233ac7b34049807a109402d91a303da3412004c009009205e40928049001201c477880af23d63b5a057c049001246cc7814049824a002402490ab00120124092817f0f4204a48564049815e47ac2208125001201243bd8127214e149416c41278012012409290e3207206a49bd4049815e00240938125207a4afc72e8419009214347b7809b087a058492380171b2624ea093c121024a002409390e31e85049e0578565083201248e183bb003a026c20c843d02c200e421181910a6251048f2940b0af23762057c00900e20494842842302fe1e84273403189a609da004c03100123c540188009015e04847544031815e002401891eb00e2047e75080cf82423be2018c009015e033c08f902100624e5c676937f0801047e7f680ce81ff11249b584251d55033e0388ea11df23b5413192bf1ace1bcc29286ff03e23bd2057c009009202bc1168f14815f02bc8f580ce81b7495c66740cf815e106421d83d7013647dc2b291c319924d2c01b801d1fde12942c3927323ce120425384a3093e079491e85e90c4e48b49cb824b0ba2153c0e28296815f01c41168ef88013110406780c70012036c07f811f088209b412c80ae823f00e405086fb0fde28ac23884831e5217047bd93af02b615e421193f081ff0024067822b1e92278437d86e328323e02004c0db23d640842208071019e031c136804923ee15948e180170ff6047c093812d027603fc004859307aa129c25182590aca05641068b31155e2ccc17388b082b3083459b400980122b7207fc591094a0f52004c56515b2470c07f88070f9e096400440ff9166390c5548a6f15ad002607f825b001104ee57c8ad501de164c2ce8af115f623fc57f412d84da089c040812d0a4238b44f0412d95f22ab407f8a6f09661efc578821d15fd049e0188126823f470c240856523ee00747f78017025a11ec31191eb0832047c0cd923e819f036c6648587269649cc0d7807508760f5c0248441019e28ac24f9301094604ec11a82070b26238c08680bd0a564f6c1ba85368277036c0678a2b087601d4980856d035e110492d40cf9992161c0d7927300ea10ec220824d019e41d42c9826b021a4df4a4840cf835e49cc09d80db199215e412680cf02b2085c11384410bfa31ca10bd40b209d033e2b981310b1e162c06741afa4e6036c20c843b07ae026c02491f72042470c664803708e2160c0d782770986085c153825705964d72153ccc90af2108ca0540db80e2022406d8f630457096411540db888201c404480c704da229c41e829501b6108c0bf8121244a1e843f48f61089213e420440db80e202242208295018e036c453826d0872108c41e883b244a2b7c26185cf0bb609da14ac8a71eca08ae02d921d26590226038822d0072028437a87a101124de41154089814e01c4044422d884633242bc822d27e10a1e28692be84af14949e9422b84561122112c38d23350796322841908764d2c91e828108ca48b426c415ba4e63e02044d2731ec901c6038822504ae0894092842503ca02246d78db31e06400c8378ecf1d7e0a9c265815b07522cba038c1e500e2022478a4257953e07949cb422580e20794220808b01123aaa0f2c25703ca01c4044844101163e02106c5250a563dfa0f2c03f07be51544f040b58ff64ebc02c857921f249ac10640af8bfa2bf2044c08900e2110414a81250116108c02287f31d46400c2748ea6811301c4211844101160a543f98ea909da3a6a038c07101120324044812500e205fc05a408980e20224022822503ca3aac05782a71d7e47042e086f31e221bfc14340af884a3c641c5852b1dbe057405741e5844a02240388045078207949cb8f110842131495b8ebf052e33b40ae8ede844b02240388eed27721bd43d082251d5610941794287884a0a1c3fd422580e2022477693b90df244041e081e50449082e1c6820a811301c4044939703524daa044c0450846022214bd397015d0226a1b93ae80e304940448071052a3dbc12bc42507fd01c60448295024a0f7c90f8fc50b7e012465789e12642150437a84710f42110c853829700e210f412b819102620df42988171207a072407b822707260e542e883450f220a7e109829c852f022414a812507be278437a87a10df24404657906702d24ca48574089852e0a5414f83df243e00fc4f08a2f1e561bd43d08443195e1504044837d1e950a7e1ef89e10dea1e8401f8a2f0df244046578f5902d24ca47c2408993c21bdc37783df264211c40449121022629fc7be4297852a49cc14b83df243e00fc65789e12642150437d86f508e21cb43d084431fa605c40988d7101ee412c1488227267248da14bd27307be0a5414b842106c50a5e2da93b924b205a437c86f522021e8499490c0852b00fc40242738bda3ada132c5291e310946298819f036208de1b9851a844b3c441d18f1883e34c8c99641e5a4e63c0a0e9c439190241ba0e2c423084243020e0c1251de1) (ReplayFast.packedGroup 6 0x29437986ff089e4a2c8648175295607241c391e50b0a04aa0e6d1eb016207fc8fb8565258617ec00e859f1bb218fc33486a104760b0c8f240b18cb60afc167823b03fd021e00080e9069e00cc8f5800103524e8416c4033806601040434033816200cc03581cc816300cc0358f14806702c421880e900d614d46d58ef7082a059413191c10df61bcc37c87ef0dfe440488590f90f0a3c0402c8021233a0b4c7878579098a17e428084ef0b1600ca058c1650082029437d86f31146241c3f794290d3a02c41ef44578d2a3c620e6c04101421bcc0e684571e21073602080a10de61bfc0748ef91b5e008450e8f02831b14c4168812b031a127425f84b9039a146c33384890c3245fa074c7f3094d02be88c86f70e12010423b81d7015e03a2253c4a700020b62253d1c10df24404253806b09524bdc78844a982ca13140a185271e31129e020808708ee01ac78a81331e31021e000808705b1128e1ff82e289330c2408b821c856305940af82b089230524132448f8af2408a243c27b1d1a45e21bdd2090419076e87181c4803f026c00f4055854e0834027c4cb0661000e12d871d00060dea009c039085a131491280a10026481a01ac03500aa013a01ac1db0df61be44519101006a172a240cd49034a51020edd2bf03b511b65618353168d11865e18de288a70d74179928303c90b861ce84528157020c055827c82030404133c17504cd0a6634a8cf482fb019c21580450736028499086e102fa1bcc31a854304ba1e1c07a82e1267a3a0423087f705321f544ca875d0ce21f9a232c69508c7500c8e7445da392466a025c6e5101a089c02544538856013204bc097071d11461cd8f98889f3bfc8728ec8889310bc221c8ed2381110634a81ec887f0f6c900877d0f0e41b4245842b00b60e6c2d98cfc884b01ac0004423898a4adc210c5271e2d081e8fb801707ce10cc9ea8c7e827f081c09f435584920d5220fd22d05160532209c60f2371102e000835c880f05c49764031886a00c2200c69d028d0ffea0c81c087bf098c2d68aa30b8e4eec13d92d110423a3208cc65d023102c621880b085130afc14440ab820602aa09fc123027d059e1c6816681d713dc07543c98aae3fba01dc03f0075086626a8218805f133c31e4029805200ba144c2b70791059e0b38288861f05ac187430789ae0c1a0edc9e123823ac2043c1db07be021c1c543f982be0ad21fac00924750f9e2b292c8801300242a343e380124cd2162c00905890f860048e7287bf00246d043dd8012368a1eac009216d0f460048da6828f00240a343cf801239321e2c0091cf10eae0048dde8753002473843a7801238121d2c0091ce90e660048e64871f0024296438b80123c221c0c00920850dd6004909e86e700248584371801242e21b3c0091f950d8e00483e086bf002485a435d80123c1a1a7c0091de50d16004908a8677002483f433580124222192c009211d0c8e0048f5e863f002471c431b801238ea189c0091f910c260048fcc85e7002475c42ef80123f3a173c0091bc10b96004908c85c7002485942d980123c2a16bc00921750ad60048ff6856300247c742af80123cda156c00920190aae004900e854f00247f04297801237c214ac009201509ce004901084cb0024765425780124002116c009214108ae004909c843b00247e0421780123bf2106c009206d07c60048e4e83db002485141e580123c320edc0091b490716004902c8383002482041af8012411a0d4c0091db1066e0048f9e82f30024822415b8012380a0acc0091e4904ee0048f76825b00247b9412780123d12092c0091ed103fe0048ea481cf00247ba40db80123de2064c24903b502d633a82aa815f150407340898c160aba038c38315a1018e5688088809315d4205400980121104000400980e2012403181c100e201240318ef900e20124031812d1d4202bc2928ef5016a0022057c06300e20124004812d153e3a82031c127024a002402480af1b36367c0648ea300c64afc8e08ed729163ada057c12701fe02bc06d8049272d02be0248009015e008207fc0db009236bc01080fe824f036c0928049024e04b409d93df02be05941398cf88277002405186fb11461b8c3799123272904b611681278092049478180db24e603fe1328f1081b7012407f80db08461084a13939881b7002422480db0f420fcc37a882d0b8e138c05140ff8012012407f87a10dea20b405080a3000e04b482d8eab084a049a096c3f3236d049e004804901fe1e8437a85710141036e00485810891022628e84cf011102c637f8502815f02d46c4408989a2046203bc0db1969012603b8049001200e4092833517563dc203bc0af0012012403b8039024a0cd48574077801201c44f086f50f421bec3f780890b7e110421185ad01da4dac2a0852300ee095421e81912892005c1dd83bd08262b4425286af0be215e42fe859e80ef24ec05840498012049c024807713c21bd43d0803917564dec7be4077809201c4093800900ee077412d80b080ef278437a87a10de61bfc8d090e326f63d1a024c441024e031c4f086f30dfe00e4044812d00920b741fd813b084a341403b91a28277372c010404993c21bdc37786f30dfe1bec48380211c1a372c113919b07120122096c00913c21bd43d086fb0fde108c2d680ed26d6150429184390ff6))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c8ce86670b2640a4326820280630624018401982e20a9400c836502c2157a021c48309e100ce05190d7285100160908004802b052c051400581c6109400280a909ee00540218ebf1b5e36c43c585ed1df23b3c1cd80450296132c23c86f30df21bfc3c3910125ee074c78a8f0308ae10ac03390c9251613cc3ae825d02ee11cc23a85b10b5e00cc1204043808600e402d80e30152005404e8fbd133e37a44f093930df61bcc37b8fa51bc6241c37f86ef044e097405591a2813b02a4212800525ee1e2c84b8e4503a6029a021c09d002a010c2128005015214bc63f8425000a02a49d7852f093604c425f858d1c7e11c40e985951d1e111c3728e0c813b00e400a809d1dce3f1204ec0a9084a001497b809d01c6109400284f7016204bc74880e881630f6c0be409d81c610940028e5b215617b44f090070df61be437a84cb02be228c88090af239e46ec34a83ed09e60eb404e40a981520b9421282d901c60ea41f08015061200142f682ab01d2074c11640a9884a001400a830905b200e427b80a90bda0394265815f20420b841ea40a78c4a421204ec03900b60054376870122e5001609080cf000a0054021c99f21f5001606f80cf000a0b8c17280391eaa0aac05380c70d3e040411640058086027421780b101c2001480c40e1819e037c021809d0162038401c815d014205ac29a8131098a10bc37d86f3120e1bfc53b817503920e240b1919b209d058e1cd91a682bb033c04e89e101a205ac09893190546057429a83e90de61bfc53b8175072e0722070c039098a425c7fe813101c240cc029815d232e417423881690e1903860b585350262278437d86f3120e1bfc53b817508b902c623f80cf013a010c05890070a6a05ac961840304ce46aa058c0cf013a10bc06f869f014e229c6f1409d819e0274143904a813b010c80a80d1013a05a418185b4813b027485e91ff08fe429a04ec0df2126446437d88a3013a058c2e4409d819e037c84991190dee1e04377805300864054068805b013a05ac4f2409da2321be4880805301a202747418e8707b60eb4853888502c613cc261830e8087037c06780e30072016c070815f08f2132c74290930df2440407490a7016211c402184f30a4631fc85e81638d2a4302058c0cf0072016c07080e31d0a037c84980e9214e11e437986ff0df6228c0b1904b0a6a31fc86092770161058e0b183ed0072016c07080e31d0a03a485384790de61bfc37d88a3218214d463f91bb0161058e01c805b01c2038c74280e9214e11e437c91010dee1bbc37986ff0df6228c265815f0a6a50ec0b1931b18fe02c46b084632181058ea1d85351d0a038c01c801522aa19e463f80b11ac2500c2e540e9807211e437b86ef0de61bfc00a842b06a2455473340df819e00e402d801501be03847e9878b05c5037e00a80df01cb0aac3c58f9481bf00e442f9233002a267c47340cf819e3c5400a8ebf05b214d43c58ef90d3e31fc78140cf86ee3c42058d1a12179021e0208165241500d623894af0d1e054a019c5af0b624aea00ac087006a00cc02d804101620f548e086f30dee1bfc86e87090f02033c0b282ab204a032c9e382e302ea14c400a82e507361b6c0e883a9240211dc1ed80e5045a044c21c83c9093608da00ac033006a033c155902523821bcc37f86f700b60104054839d002a4322067c03501620f548e08033019e47ac2868178819f00d41728477006a0b948e086f70f021bcc37f803300820ec41ed822d200645a417140b1808202840208ee701610056065801521ba08f2058c6f70e121bcc86e86ff006a0ea4019805b008208b405882e506ee0b8c29890030872126c9d781650556160c06593c702ea08dc23b8f90816300d40588179045a1be488086f30dfe0e941d4803314560b74054847107fa409453b8319055605d40b291e514f60c1c20040b1806a1be488086fb0e5a00cc05882e50152059451b82d681631524372822701bd02a611682e30752008201ac0350a6a00cc961841d088500d60198449010e02a485e8033010e02a48e086f922021bec4518165006a424c23b8133218100d69c990c100fa46ec34a80348153059405491ed006500c620a84cd008e008429a8ff3090210d404e92f509a600c424a849d1af21a0c20a924724e2525a054c0a9016200cc8e086f922021bec451816500fa1054266804700420ce497b9393215642bc34a8239006b0fcc01a40a9810e033c26683fb086a14d4960803300b6470423b921f0de60f6c37f8259015205d43a690ab026642ba067d2f704b2011c06784350a6a00cc0208165238211dc90f86f30dee04cc1ed86ff0e1242ac9939003275e126c0ba90190b06032c7c88236819f10d429a80330082430c0b291c1087e11dc90f86f7215e4e3c38490030102386c80e40b18a6a00cc05880cf23821bec45180e9212e118484d40e9886a4b0a067c03308624e2a058c0a7114d021e90c8033810e01ac05880331dda09641058f188067033c058803323d603a49d0848d1da503a601980cf010e02c40748163040e3b920b1c163241103a601980cf23d63b5c0438033040e033e07480ce816303a40678033010e02c41f3415382ca12aa058c033010e14d40e680a723d602c4136804123ee159496192f70bf631fc00d84030c7e47c4350886d067a0d241a9815302ca) (ReplayFast.packedGroup 6 0x178c31b835b0546358405440a782fa074c3fd9003093600841708059042e025418781652382075c23b80cb00ce0e6c37986f70a82064c384805b03c60572006c1670a464b0c006806b06ba004c0b5400d8a4e0f0403580ff01c604944f086fb0de6228c0e894290f924994348869b07360e84006839f0a821f9c0e685b70f1a04e41b1923680f3341c0e980790936029c3a6432d82ca0ec20b3c167065a098c1f4c437098a10cc20e81d102de01ac1ce922502490f86035811f0f1647040b143d380d60ce2131c32d086e098c0b3817680f716b401c807a876313cc5b985ca865b00040558263065a04b4009813a865b0004055832d02ce10ec0f6432d873a0cb4131841d13c21bec37988a307620b8c1b98b0f24490ec62628013234e0f52196c0010156059c131832d087600e405086fb0dee1bf4371878105ae004c11583ff0662136c8f58bc5066903d61e981c081630e7401c806101ea43741538df7038a0f6c33783510762017c058403583360f7c0e2803523850f7e1ed921e87a307041068179098a0cc2196c16701b5098e0b3843d086a036a03dc07b13c1059e0b3843d086a10e4000813b01e603a401c826301ce0a4e2d6869526ee24cc3ed84df1f5d098e21a843d000203a409d843904c647ac871812684c703cc1818159800203a41ed813b00c248dc90f812702b204c42f6810704ca05240a341678a4e100c0b3812d05c6102c21d822b00c2098c19a83db052648dc90f81c1062604c4913810705fb0a540a485b48527022c096426382ce149c096843b04560b8c1e8829304c60dcc34a8faf0fb644c2131c3f704c637dc1894263825a10ec11591eb0382102c030839d02ca098c867829484c70fdc2b283bb003604b420182630d321ee42da42938a4e059c09683d108060f8c26e84db09be489c189813306e6098e201812d244e0c4c1fb91eb0aca07041dd801b0c0205540b682fd0b6a0fd4149832c82cf149c1e88405080610dc21981b500d606a401c83e107e6132c26d84df04c6158416c823902fa027c2fd86fb0dee1db43c08bc5031a4e4c2b294af23ee048463d801b02ce055419e85b487a30f4429383df086e01ac0d4803907c20fcc26e84df07d224cc0be43e9999a148c66985fb033e06ac61c86cf18110f8621b806b035210dc21981b5073a079420e922487bf149c1e8812d05c6061421d829507c608ac205803920c60cc21e9d22306690f460ba8523087a10d4288800101d20624132803907a21a3c23c815f09961bcc37c90dd2202270c279815908e204c425c43d1887a10d40c4826502be14541e881ab03422b1c3638ac887a310f421a818904ca057c28a83d10d8e1b54607819f16310f461e886cf187e067c5a643d1981a067c58b43c9818610dc8f080bb070750c40e540b3870602ca1d9c19b21c60c221d3d2bd0d820e0c05d438b99261b1c648411d898a04721c3c649040a17820f8c48508fa157c91f86230bc20924306417f96b2304c0408bbc828b0f5c0f8408f80020d3c0478335070e0b942dc8039060602840bf85310dfa1fa4939833b08520cc42fb84c30d5e47a2047c08f05c9037e2d989e10df6228c06f408f811e0c92008c01107de05121c3c25b05c900160028dc886ef00146e24365800a3cfa1aec0051d510ce60028eaa864700146e34181800a060218cc0051ed90c3e0028f628607001419142f3800a3cb2170c0051e510b660028f2685a7001478f42af800a3dba151c0051eb10a1e0028f3c84cf001474d4265800a0aba131c0051e7109760028dbc84b300147514241800a3a7a11ec0051b1508de0028e9c842f001479d4207800a3c820ffc0051e550566002815883cb00147be41d1800a3e1209dc005027507360028f66839300147b241b5800a3daa096c005025906a60028ea6831b00147b0417d800a3dea0bbc0051efd05be0028f7082d700147c04163800a3a62093c005024d05860028f4a82bb00147a44139800a3d32097c0051e8504960028eac824300147a34101800a362207fc0051ba103ce002812481d3001407f40e7800a039a072c0051b9d036e00280da81c700146e640e1800a372a032c42d00c9037e8dd832481a71a2c9eb40b18f0e11d423983db07360e9c0bc813908524e9c9c2875d25f615ec26486388157001405880ff0156022c1a740b181560d3c16c80b106ba034c17985ed026209940af84912412051c08381a881a70014058835d01fe14c416c80d3042e10a406f826505361abc8e086fb0fde102206fc2d901560d3c058835d01a6085c214880e81a7001493980fe819f008c00b80f2816302ac26282d9085a0d3c1cd85b90f3a1cfc86d86f3148502ae055838b019e02c2055c0cf0156114a067c0ab000a0d7426280ff05b2033c03a843b20420f4c1c585790239033e1ae82d9042e0e74810838b291a10b453540ab800a03fc04d83d107ba10f416c80cf0906034c055838b0ade206a055c00501fe49cc10b8429073a16b406f826509964ae47d781470de6052c91d80aa81bf001407f819509a605bc4ac8146819f0b6417980b1071616b411c81e481630bcc16c8165241247ac0d440ab836a06a2054c00507723d3c2d68e6e814f02540c9818c81471b546ad407980f2161c169409d87b60eca033c4391902214a02dd3af0b061fec0128017093614c43a687f907f6)) (q (ReplayFast.packedGroup 6 0xdc00c800f0cb2015c26184d304ae057c279847706f608740a485ff06fa051a021c0430675006600781910031010e37d87ef007900de04580df068900d621e800f006a1a0c04d84d1247a49cc92580ab0d5e00dc01c80a10df61fbc021803d07a9010e14c82d7007b10a420440378182381c1ba4035a4e6003c0178531249602ac32c80570d7e06640118017004a016401a8193248e0fec20c8301091615a42b983bd08e2479429f8579006e07b410e813306e900de15891a90de61e1c1e68429133e0b5c09983d4806b0ff4923401980ea066435f84d100dd003e29891e909a2015c0c89441005e00642fe8ad1081a0a6c92580ab087a026c00780630086358c08282b1002e00dc238944904aa130c04f86fb0df2241c88084f309de4e3c13d82270daa06ba007c1910a622b4400c85fd0b7e146c24d848b23d21344261829b288200bc92580ab00ae003c16b822d05560b940308039006a11e437986f70f0e1bbc3c08176801f0644298851b09360a6c92580ab001e0ad412b9223007a0a9c05a9118801f492c0558039032214c400c85fd23d2134402b9441005e268428d849b02be11e437d86e3007a0cec1bd825b289a43c40a3938f001e09241be8221015e087201ec6fd0a6247a4261833080330644298851b093647a4268840d05362b44a20802f249602ac02b8019045a0aac01e811905ca022c1ed85ff0bc2179412481e1243e051c8eb916f0442155424c403d8a620a6c00c82ab0322146c24d822d05ae47a426884c315a25104017924b0156015c0bc8035807a01841ce815f08f2488c37986f705ca1c246fb8569020a0c2423884a50196078c98481530d1e07ba00cc1910a62146c24d91e90986103414d8ad1249602ac00c8097044e0834153803902be11e437986f71f5e1bbc3c08381016200d200cc0b50a6247a426881910a3600bc56880570232103414d944101a617fc00c85e10bca25ac1a9850f028e1aa40b9808f0c76014c09880f900464aac0db802d029209ca00cc019016a14c48f484d10322146c017849b15a2015c08c81dd081a510492580ab087a17fc1c385e10bca023c12486a922de18ec062813d0d6e0e0c8f7413d837a00b40f683df05dd006605a853123d213440c8851b005e2b4402b8119081a510421e813101a617fc0f88019063a1782069c08b064a0d1434a8032816b14c48f484d10322146c0178ad100ae046414d9441087a002415881310032022c1fc4097832214c428d849d0936025c0ab8141016a0b1c06984ad0461034e0ab81910a62146c24e944100ae35cc2e88008816b025c09e81910a62146c24e815702820a6c8f4944100ae10f427b829d01a60024158831502622da46218ca51916040c05a413d82ae14c409e8d73072a00220a0c1910a62510402b924b087a41d40ca813d05e235ca04bc1910a62146c24e91e909a251049258057087a13dc04b9075032a0be4178802d241206ba04bcc4319322ef46528141194625ac641815b071e025c3e18c8b10060cfc93c86a90cce32820adc6cb0d9e3284647863b0dcd050636382ed264a0e3a02bd24b03220a2c15b82c10586186c02381150d7e016c14b83dd078a14c41628ad100ae08ec0ad8227188632646458ca502821b3c3638bbd191e328c1a5839680f3064421e8078832b0a7c16841938322134c14d8155125644520bbc03f07b64e1491583ca80af492c0238a9701560ea402b807513ea0f3a02bc09b05061fec02b8053079e0c7c1ef83aa810b00e44f086fb0dee241c377827b15160212072ccc306ae051a071c1ed230a06ba060c44106e9019e03390a906be05dc06180e3209a030478984371f62224485f909521820f6c6f2406786be05dc06180671faa01d486982b302ea4e3480b40e381823c4c0338fd523821bdc38486fb0dc6241c860835f2726425490f825b21e209e40078081010d03061af817701824b5c85f40c186be05dc74585eb212a019c7ea80c1292a4132033c1771d163a241af8067048a3c4a033c0e300ce42a41af878b212a0f6c4f092230df61bdc0f09321195e413445186ef044211c42a0835102264d04152845f217e26d486040e386be4b9c0bb406786be05dc973835f02ee090c78980390186434c0c5843700ea36fc96a8e89217e33241b68067218215fc22f40e187161b543678caa80cb02a403292f703510196054929b067247ac11b806507d102a621b8bd880cf0e540619478802b3be41a780150186047a00ac06700290256293947e80cf0d3c8b6811e802b0d3c08f8ef7012a3bd40338d0701521bcc8e08eb5244e0052054c5ad023e1e6c97d8ef125aa332412a848e812b3bdc2d6834f023e10dc0548d07012a3b1c26591ef1c7a47a412a8ef10d5e10a41078952815314cc1a740958466065414d837f00f302ec186826a80cf14d41a7405b808e016c266804700b63cc420b83fb00d614bc21a861b05821afc96c85170936019c0c8800480cf105c30d82c10d7e184435280470322040412e80e101ca06ac03d85ee80b714d402386dd01ca0b04161827101c20ddc30d86c1008e1acca558d0a801b003402d81e50a46059c961800d014e01ac02d81a913c21bec451937702ed016e2918167258600340538c8103a64ebc24d80210b06025403c806704a2064c28d851906f20dfc1fd83270e9e199c02d9029049a) (q (ReplayFast.packedGroup 6 0x66001936303c900560b580310391003600381c903a2000c0f28005098a149c9b192b7054607fc0988c7f020e0abc9118160800f0744002878b03fe000c0f2800702d6278437d86f91146440426286950659001e3c581ff000607942628527261211c41f34005800a001c1ae81250b66000c0d491bb04721f6c0b18019002a436c19c4007815600dc010814b0006001401e80071e1e3b341dc82ff06563c5a003c03d029600340038015003e00cc052400d806e02ac006802f0f9a005201ec14b006e0034a1d803702e202ac0618005049a2ad201bc0ab006e02a400a40378006001401b8f0f08463af201bc03723821be488086f302ca11dc1cd85b3007a260451b8f18807b000c0998f12806f000c75d84c5008a0e6c01e8ebf085a013201ac18509f5001e055800d0b5a001c3e680ab082a003401e8eb324c22332003c019006a1a742d6857f0b8e001c3ed4035800646b475d40338736000c37d86f311461f244da85b4805f000c7888eed26c63c6200cc78b0155001e00387c8801b00340558019002a10549728483006d00360558019002a1054002800d25ca0d72006c02f0156006400a841508e2000c972805b03520f8426286f30df23ebc8808259001a13ba017c0ab0032005420a92e5067100662388003000a006478a8f11008a00bc05286f92202115c53d402f867202ac0618165029600d475f40198156001400c835d006600bc001800500323c3c262804508e2029437c9101084213ba019c00500323af42dc800502ca000c787839b13021c6200cc0030b5a00cc022801912661a5478940338156000c01e8033005e06a201ec03702ae02ac0a581850a6a0f2201bc16502c500ce21684c508e207f41cd8033047a040411b80450afe052c5a7824101a215040918eef027d00d621b8343056606147d64033815600be0a58021a44e0fec9724019885a16b402291df08a1003e15e8e5505ed001605592f70bf6105c032827f002a06a409280fd0671000e00292f70005001600780050bda045401080030a6613dc017830f05c2029c00c83df063100be00285ed0042003c017820723821bec451803c805f17b4007802f006307fc0e88477026500be02285ad0afe000c29984d3086a062428e85ed001e49c4021818304720b4a002c003001e001410b802f00d6099a017c00f050e003c4f086fb11464ddc1b24005806200144f086fb114600f40078003005e00144f086f922021bdc3c086fb114600e40af84cb0a66016c0e9803308e241a45e2846502dd00ce09889e10df61cb425c848b006605c4a1d804b025e04e434a80348067358401982af006b27843798787007201841ed89d9078d00c600784cb005e0014001815f004200c402280a50de600d408081d304b23ebc1e9403180d6047a002c00f0006008429984f7061e00dc00c800507b600c201bc00f00420c3c001802f02be00dc238801922321bcc37b87870dde1e0402781dd0262003c010830f000a000c29981d3063212e4030848b02ed013e0078021061e00140ae922303a60c6201bd069061d00be001800f005e13dc2998021061e0b8400c800507be00c60538318805f132c27b8031006e032c4f0871b0e261bec37b836911461c24017803d801e00840e69377039100be23b92b7010e04cc0178729071d00de007803113c21bec45182f326ee07fa018c003001e00c4035816280630084001806b002a11dc001806b001e04cc092402180064bdc001800f006e00e401e800502d6015404f86fd0062008410b804f06310156007815f02ca085c2f682e0807b00dc007803d00aa0a1c265815f001e278437c91010df6228c001841507621a540e840558062000a01ec037000600c401e404388be49c4237403d8006003c02d80210b5a00e44f089950df61be434a88a3220249942a092c908e20d940b7807b256500de0018ee9001e04041ae83390062008413384cb029616b412c839d08523ebc3af86f30dc61424052403580d6000e007800101d200e405086fb0006039c45185b32376036a001c00f000203a401c80a10df61b8c063813b04da096ca0c8adf024e09248f581470606000c0ac8265200603ca017c1030301007e022803900290066035835c801f003c06191ef0a66064403c80712689003e92580ab006a00dc00c8039001e0b5c11682e507b6488c1ef8179061217b409880a105561bec37b815f0eda1e041d7832f028d003e01a924b0156278437d87ef120e00dc00c800f24e21abc00f80430b7200bc01e81ed0d320a14204814707121b541f58355256e087201ec39b0dee1e043798039085213845e2402f84b617dc13c8429044e083200fc5b9249602ac4f086fb0fde006400786af003e00f40f6401f801e1abc01a8019249602ac4f0804307361bdc3c086fb0f761fbc3798039003e10a40f08bc50eba17dc13a84db0db1007e0c8800f0d5e49c401a8019249602ac01b89e100861be488086fb0fde241c01785310cb2015c21e806310b6015435d801f289209542fb81df04f209ec1f58147044e0e24237820d04ae0d540af90ff0439007e37c91010df6241c011801700e6007c0aa812b04ae057c26584f308e211dc10e8137080e0834112814680ab278437e92710cb21afc0cc8023002e055412b815f04b6438c0a48055271e051c2af82210191018e92580ab006a) (ReplayFast.packedGroup 6 0x440437d88a30de6000c1cd80bd8a9201ec825808ba6ee019a03dc7c9146e414a013c05b0a6a009c26086690179017e34a8527098a0e6c21691750b5a170a00ac06106a24534089805f045212e408d848b002a1c2a03cc2eb03ea01f2029c053011601e40f9807a812310b4293946080fb01f411d400581220012049c09300090556212800480a3014400240b7816e0012034c0690009054600083b280870004021414b82d2094a0a4c2b90511051620f814e8283218c000413b815611ba09cc001056104b605a8a528253021c22c409180d20242049c0690125001e0038000824f02ac183412380020d9a08ec0010625041e0008308818b00040cd409780020b9a045c053281e01e2041c0ab0a1501de66693db0165012e05a8fb0800301dc025822d000200140018013045501de00080050006012c09b80e70b0e022c81080d5005604b42c88593012e095403b82e505c64d8c0a3837d127605e203bc04b026e039c2c3808b01aa000c810802b0b22164c04b80f3091615e403b80830669025e0238131000601d404b80df0246031c05e8ccd0982018c17d82a123ae175c0624083800604c4000800504aa24ec0e08107024e0bf203bc00300ea025c26285270d6614ec12a80df0246031c03b8ccd0105035600080050006038a045c003023a17f4086808b01e6127c07381310002001403a8097011e15cca4585410b1e163426080c9018e03dc9ed926901aa089c09c8380823b022c07385790006120c09d8335023a0b92071c06700260b5a070c22d04ae057c1bd409b813604a2025c04b01c20004002800302820efc0718013066905060708145022e05020a2d48b06490506070948b0275045e2d986950002001401c899481c70efc172404b81c200040028003011604c4083814701c6012c16b40e381c2022c0838147000200141ed803f01c2014c001839d02d250ac08b906914760a52070c0e101c603d60008005000603d2071c0e1000200141e0813f07b6488c07180fd81fa05e209fc001000a076c172413d8116023a09dc08b0689038600080050006038481083730702089c95f86fb0e5a120c2b981310a820dc40f48187052211140a340e18ae61504000800501c204e60d7815113c103860008005044e4afc37d872d0002001401c81ea8043038427e40078042001a01ac035000d04de0a28006825f514c003412d83ee001a094cfeb000d049e5a180068017002c0df410b8016042a092c601000d048e47a8006824332dc003411f853a001a08cc44d000d0456147800682230acc0034103a3c2001a080d4b7000d03fe917800681f336fc00340f3a696001a045c08b000d03a61eb800681cf332400340dfa332001a06dd3d9000d034e0cc800681a34b5400340c98346001a063d37d000d031600582808187434c00340c1801648f205fce17000d02f64718006817702f4003407380e6001a05cc00b04ed01a60348006816f02fc00340b58186001a059c0bb000d02c605b8006815f1fb400340ab830a001a054c18b000d029e0c78006813710f400340978876001a043c437000d01d603a8006801b00340438b9b0daa2e12043c6c70d9e2e0a03cc079000d020e2ec806280f7001c101934703b202e203cc201150a02e2038c00700e6084c3f6406f8016001c1c280b3017501ae6388c770da231d2032cfe720a6414481f807b07b1018e2a7805d80ba1b4436586d71aa9017602e86cf0daa360a02ecd510d8e354a02bc0a9000d004686e801126a101562ba851e809f4a6461a404da4e6001a025c2e30d324fd2021c36705de28dc189403da5b6001a01bccf1006e1b543688d4a806f353436b8d7c80670704931817880632aec0948ab2805f001c1d3889b0d0a055200fc4c5003300e49b3401587964e14154400d972a2e4c3648b808017026c003c00700d60004003c015000e00342d68005007227844ac89950df61bdc34a88a3120e1cb437785c50066007c48b919b044e09e413080ff005e079c00589e10df6241c8cd82270dee1bbc01c808305be26e413c82610b5a228c2e285450e5a499c4ca86950d221a6c3798959072200643ba84c70f1e3ebc1b1402f80720b541c887750ee60c44207802f00060c8a017c75900ba471a00fc00d000e16b400289e10df6228c2e286e30fde00bc00f8539057500be328865304b617ca00fc007050a007c00680070b5a00144f086fb1146171437189070072265434a869b12b2005496e8361005e1d943df80308067097c11182788063131c12d92dd277617742a9839102be11cc3bb935d0f8a0e3a017c015000e00342d6800513c21bec45185c50fde241c01c899510321f5412d802e803f001c002800d0b5a25644f086fb0dc6091c4838039132a1a54348869b0fea1dcc00f402f8b5a121c13d82790852044200fc25b25ba0a149dd83610721006601c89172336089c3fa808304f21dcc16f8261072100360068015800e004c002400d801a001400a8003025a17ec00c85352586101400f818d23d640841f394af02420b64238868f257e059427a401f825a14d400c85fb07b6355a00cc52304c64b0a00ac003036a11fc096400d800e0014009800302f9001e0e88005000e43dc0b540078276105c29a81d1000607940028007039200340b589e10df61be43969101002a04c400c82a302e2012c0b082db2875)))) (q (q (ReplayFast.packedGroup 6 0xc4098800300b600940b88395038e03dc06780a908fa02bc1b680e709420154096804b0b3a165c029824c80ab14d425f40258066001404381190a6a00c40988083000e000c02b839708960bd42ae81a10186009405840358c3e158a019c031000a14d40208427006900c602080050a6a00c4019803580f601bc02a40338062001400385350006010402b8087006a1044019806106a601c456486cf157d01c6002805b0a6a073c0e580a7165a195c0958073015e09541294033800a00c429a8003010e01dc02a4031800a001c0aa85350082016c02b8087023201fc0428349066600cc208808b0aba195c09080710206069c018408b800601da042c07f0082001404381190a6a0e5c03d8a0905ea02ac0378acf000e015c208855a80df000c043806f082e093a03fc005010e046429a800300820d1c0d081b3072e030c05882f5004b005c012810a80f7460c35684170251019630486130d4901869c085130165015602a8b19162e1b1c588405580aa2d3436a8b3a80ab1b243678b38808300140438003008201dc577404180aa010457240558a6a0012020c005000e000c02b86cb0a4e2ba4575804b0b3a16440aa80cd15c6424c56980e700fe0a4c840400580020014020800302aa00e405086fb120e015457780610d961b3c29386c715d22bac570919b03822bb42b3859d25590186002804100060154577805902ca2ad457281bb15c20e343648147220a017e0b683e280b3041c359811c80ab000470c889b00ee1b0c879886d07ee0ae48e980e50bce205454d4041822e048c0b28041000a000c1b98527098a44140bd91c10de61bdc0aa8ae5156a20dc0b680c9055a0dd4065871b00c208fc97d40518a4e1314882403381560152002c051000a2b0c01985fc80ab065c02a40518066055401c81650532048a019c155006604e404d8165023a004c083403380a209240aa91a90df6241c379800510522b0c2ec8ac700b2000c01940599586089c8cd8ab30da616745624051800a051c34c8ac70bb22b0a002c0050006055c0aa91a90df61b8c028811d05c6128c12d82490416051a028c15502ae46a437c9101000a149c1d184c5028e4d74124847102a24adc8e1808e800b04f40ab85fd00b21a3c0bd834700a2001202cc5fd02ae11b42fe81f880ab036c055840301610146028868f08d901462be84af002b28ac1264005806e00540288093000a166c25983bc802b005416e824c802b2cd42ea8014808b005400180450832043400083fb00b2015409c8c370d921b543698c39184e30d444d84b506b60d640bf81f5021d0156001810d022a049406d812701ae226c01f8deb1e6612bc32b80550499016600a8003008a106408683fb00b22f2c09c80db024e226c06e941080b30054001804508320fec19e813b02720434126886d18720c2c3678c27095e28aa00ac003008a1064668824d07ee278437d890704fa09ec1108255002a0d3405f856d268d00561fd83f7181204e400a8124808b106c01580e2807f00fc2f786d50d9e360201fc5ef1a9e1b1c6a6402f8d8e34ea013c58301cd008e07a822a802b008c07f400782aa00fc29a8045016a016c043800700ea03a406180d101ce03cc22d849f01f20444025825504360db40958015039e055c88c86f70e1202d429a81cf02ae000c04380270b26164403b84710292181414880f11fb24f3c80d401587120e540a583b8800f055429a8045016a000c0438015022202ac0258023005e001c02f80590262020a02fc1550a6a011405a800307be470485286f3098a2b2c3cc90ad0916024202cc04502aa00540258007010e02ac00180b50222008c01785351f863f441ed91751fb1001e855800707be3f5a00ac05902aa14d402280b50096406485583db002901660aa8535008a02d40018087009601dc02c83db215a02548524059800600548099175203500560aa921f1636132c0af92e920d22aec33786f30dee11c427290dd0f0e1bbc59080150d5a0d2c2138fc2808b01140aa89e10df6228c379800307361f24045404580b2017c0aa89e10df2440403d8065008a11c41d6943b016a04b41748d611641011605a815513c21bdc3c086f9220201140018bc5025e429c1f290ae80f7055423b813307be02d409790ae80cb14d405a80031fa63f6c1f28527075a2c6a02fc15513c21bec451853503ba02d43b1845b142250fc2728ae5166207ec58288d70b2e2cda02cc05f00ca1524088806913c21be488086f3010e02d405580b304aa01640118003073614d46838125010a055c0b683ad03aa01ec2da4065822201a44f086f70f021bec4518075008a075c8e7809d000e3f1a02fc045016a021c02f81750162030c059806904aa278437d86f71146241c3c0806503ae0ed404e85350b9609e4275822702363e72032c549010e02d402f8175016201a44f086f9220202cc12a8059018601142df80030a6a02141d683db00ca0f9481c405f808a000c1cd805f01b2029437d86f30df2228c88080bd00be03643cb8471016a14d422d83170d1e13943308acd1662067467d40d982be05940aa8f870a9203b4165405f816a000c06c815702be044c2a48fe30a6a05047f28e1900be3f9a089c76309d6284206cc045014a1bdc3c081550226036429a811b88e216fc05a83170d1e1394330813515c9044e02280a50df2) (ReplayFast.packedGroup 6 0x360018005016e02d400a800b0d42005c006868f004a00b420c85652386148c0dc81ad0776167c01e801b042a01b42f2833d029a04e41f18018802f195c17c859d0b36165403e8025058608448e18dd923c9005600280b5016e000c006800b082617f400a80dd05f21654093807d01ce0b3412684a119be038466c83c319b5005600280b5027a002c0328413016e00b40dc830b008a04e4093810126620412006c00b066e0d24178834b0712001400180b7016a06ac0e1807d00e6084c05d8403005e04ec09c83f0801700140058389009d002e001800b006200540158033238643cc6f584af007d002e01a8003006200540008021001a001402385930b3a039c00b800b049208bc11a803700c601740dc81ad06b6014ca04804b074a047a029c30507c6012c021c2e5256e041a01bc003000a1b0c35e87550592186407d84a10975002e006859d000600c40008021001630a493886c30d7a0d5c15c8088801700d400b800d0b26039c2ce8005016e000c018801500aa176c2e791a90016054400980b90df2017417284c32202050a00bc00d0b3216740018031002a000401080050832470c8f583bb001603bc00b80630372031c1ac8213281100d600280b7000600c400a8021001a1014019859923a6015412491a902a2059c37d86e30946131495b9309241e04fa019c015006252bc0154015806217f4018813d001a001401b82f90b36000c05b80150a3e0ef41db807d0036005c1fb83fb042602fc0208035018e00ca00ac005016e00e40018031004211c4257803f002a04e41f1809f0df24404021813321aa0dca01bc053064200dc0188001004200340028003016e06e444d835b06b20bac03c81f5153608542cf4053800a013e006822104fa1d0c37a89e1016d00d616386c28043001405a8009028e001405b838d001a088488d91a8802b000c09386bc801b001405a800d004200540278047006a002409c812700a6070c0de84c11a9211ec8f285690b4a496c29e84190bd1014e0018035000a02d409c8009024e1af400a800d185100d600280b5009e00d42fe404f802a0014027894f00c1013e00a8005016a000c00680090272049c35e8deb0386154200ac0530042001405a800d00b600542fe8021000a00342d385a900c215640dc81c3007a013c865856a802b0084029801480c300340028037036e2ac202dc005016a002409c81270202005423d85fd28b615a42d4405380aa00d60108419000a02dc05a800300a600d411382dd2386070406284710be9014e0108003001a4f6c66686c30d7a037c16386170b1215942d24021800a02d40008003001a04f4010805300aa00d49ed8e19199a1b0c35e80df0592186407d84a109762efc5e086d3176d015600280b5016e0024124816502a100d6002800d006a06e43d68bbe80a7001405a80b7001a014c0a8806b02ca06e45d94053800a02d4001800d0ace474c9628a85244201045d981b7037202fc9ed80628083055c09281388043001405a80b7027a089c0108157001204e402080530ace092404c92c504d2036a020c005016a0154004402180420034002805b00c206dc0204061801a00142bb81c30ab9016e010805b0c9e001405b8223045202d40018001001a49c49ed8e19199a1b0c35e80df0592186407d84a109762fcc6028ba3065204246fd405b800a02d40018001001a016c9ed8e19199a1b0c35e80df18160b2430c80fb036206e425084b880b70034002805b038606dc2ae405b801a001460580418372018a010c005016e089c05a800d07120e3413a814700aa008435786c90d9a018c0dc8c3a80430e2400280b5071a051c02a8003001a008436988d700824f6c03181b9187d010665e8be3069a1532010c38900060034010804127b61b546864055800a02d4001813d001a04e409386bd18520924029c16501890106001800d000a00849ed8be10372340a010c00d000a018c0dc8c3c801b001400681ab000a003401880b7034a06b40cf80ab0272008402080810a0a2eda020cb5d16a61b545ab4021982a300c36a8c10801b00c40068003004243cc35e93db1c321a1406f8005016e015400280b7083215948e191eb018217a42388053049605b40a883e302ce4c22010c031000604f4006889b00021b0c35e93db0bfa386416382b90c2e037c2c485a30ada2a6c12680e4801b000c0188155004217f42c880e70082003402991c300ab012c047810707be08b2029c4b310d1012e0aa80138026012608e833507be08aa020c031071200bc00281b70082149c02481470012124a024c031071200bc29381550042164407380470bfa165c02481dd000a06dc02086690b7e195c1c98249258a474c910811f029e09ac09c8209185a30ac6118c250d661a4c863404993c21bec37e890723360f42010c031004201041c48657000a06dc012802f01d600cc22a800902720d04199824d0202049c10c8049029900be14282e2804300fc25784b500410096015813c8043350401f80050372055401284eb02fd003600281b103720084017800c8083070c00240338bfa309c61b86c7187100be040802e806302d4002402f806234f40178d3e806300c46ac86cf1abd00c636480a2804b2e5c6ae80811945001600280410a6a00cc0188025069201ea018c087011500960198041000a021c08c836f0a6a)) (q (ReplayFast.packedGroup 4 0x12426280490026149c0214015812e04dc1ef831a801b00048f580030055000600280b7000200340018031002a006400b82e303820a341b940198246041c14680c4802f17f400b8ca5044e4a0c1c040178d664a0c1ea40158062000c00a801901d2005c1cc401980161a8c35080030062000400780150046005e018801701fa071200bc00b0062000c01285d9001a00041138c790d6604fc911822c802b00c4001800100161a3c8e18471002a176400b801d0032006c02c401d80161a3c062801b898a054a00cc00d0002089c63c401780161a3c08e81c102ca054c113805f1765005601891c30aca000c00085a9095e03ac17190e30381003e01380f3092e188c02380ad00490036005800310d90006005800110da09bc06982c7057201f4034400180161a3c0028003016e02d400a86a1001a011c10f85cd0b26175c0738019000208446ec815106d601240b28527003d000600280b70032039c00180b500161a8400b800100fa023415e800f0c3a14fc250801d097a491c102400f800a02dc03e808d0032000c05a800b0d42005c35180010d1e188c1b5803b001e130425e8523037206b4014846b028a01041f19366801f001405a800308d2003c2338523037206b40a78041000a02d400183e3000202dc01d86e90015006615f82cf00f9) (q (ReplayFast.packedGroup 3 0x3c003800b018600544f0801302ea16b421686f302be0042004c00f002e0032001c0030011001e0038008802f3ec4004400b82220022000c0010016421a00ac00b0002426a009c00100163ffa007c0b500110036004800700024264005c0570011000e000800700ae000c03384c51f5e426a004c00101a9001603380018002002400280b5071a051a004c005016a00040a38009000a000c05b91a90df244041d1802e8003001405b800b0d1e00e467a8005016a0004001800b0d1e048c02883728003001405a8001000a47ac0068003016e003c2c980e7000a02dc0018012801f00048f5800b0d461a8400a800f0027) (ReplayFast.packedGroup 0 0x2aa001400489e10de6001c0018000800b013403a8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34785 : (runProg 6 (evenMask 217) (s34785,get4 s34785 0) p34785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h56 h70 h80 h85 h100 h108 h116 h119 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s34785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,Z7362,(R u1 Z3 1)⟩,⟨Z932,Z4550,Z932,Z932⟩,⟨(R u101 Z1894 101),Z5137,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2916 57),Z6366,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z161,Z4068,Z7736,Z161⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z5339,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R Z6681 u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4244,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1461 21),(R Z4826 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2392,(R Z5568 u56 56),Z2392,Z2392⟩,⟨Z3384,Z6853,Z3384,Z3384⟩⟩,⟨⟨(R Z749 u16 16),Z4398,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1596 91),Z5005,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),(R Z5871 u56 56),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3635,(R Z7170 u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3959 u56 56),Z7514,(R u65 Z24 65)⟩,⟨Z989,Z4592,Z989,Z989⟩,⟨(R u37 Z1960 37),Z5167,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2944 121),Z6514,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4116,(R Z7774 u119 119),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1345,Z4728,Z1345,Z1345⟩,⟨Z2222,(R Z5412 u56 56),Z2222,Z2222⟩,⟨Z3193,Z6738,Z3193,Z3193⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4284,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1510,(R (R Z4866 u8 8) u100 100),Z1510,Z1510⟩,⟨Z2434,(R Z5648 u56 56),Z2434,Z2434⟩,⟨Z3460,Z7043,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z806 80),Z4442,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5061,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2695 116),Z5997,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3690,Z7210,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3998 u8 8),Z7541,(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4628,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2011,Z5196,Z2011,Z2011⟩,⟨(R u121 Z2976 121),Z6560,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z386,Z4154,(R (R Z7848 u119 119) u128 128),Z386⟩,⟨(R u91 Z1383 91),(R Z4762 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5431 u22 22),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R Z3260 u128 128),(R Z6763 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z621,(R Z4320 u22 22),Z621,Z621⟩,⟨Z1537,(R Z4893 u8 8),Z1537,Z1537⟩,⟨Z2541,(R Z5721 u56 56),Z2541,Z2541⟩,⟨Z3545,Z7085,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z822 80),Z4484,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,Z5086,Z1765,Z1765⟩,⟨Z2758,Z6138,Z2758,Z2758⟩,⟨Z3758,Z7257,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u8 8),Z7697,(R u1 Z92 1)⟩,⟨(R u24 Z1157 24),Z4662,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u57 Z2067 57),Z5255,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6600 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z478,(R Z4196 u22 22),Z478,Z478⟩,⟨(R u27 Z1401 27),(R (R Z4802 u8 8) u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2335 46),(R Z5500 u22 22),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3322,(R Z6805 u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u46 Z681 46),(R Z4360 u22 22),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1554 27),Z4925,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,(R Z5812 u56 56),Z2577,Z2577⟩,⟨Z3579,Z7132,Z3579,Z3579⟩⟩,⟨⟨Z887,Z4518,Z887,Z887⟩,⟨(R (R Z1839 u44 44) u52 52),Z5112,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2800,Z6204,Z2800,Z2800⟩,⟨Z3814,Z7312,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R Z7369 u128 128),(R u1 Z9 1)⟩,⟨Z936,(R Z4562 u100 100),Z936,Z936⟩,⟨(R u101 Z1898 101),(R Z5144 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z6382,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4084 u100 100),Z7743,(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4704,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2168 u110 110),Z5358,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3149 121),(R Z6686 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4252,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1489,(R Z4836 u8 8),Z1489,Z1489⟩,⟨Z2408,(R Z5582 u56 56),Z2408,Z2408⟩,⟨Z3415,Z6860,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z754 80),Z4410,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1606,Z5029,Z1606,Z1606⟩,⟨(R Z2646 u119 119),Z5958,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3979 u8 8),(R Z7521 u128 128),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4604,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1970 37),Z5175,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),Z6522,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4124,(R Z7790 u128 128),(R (R Z321 u5 5) u8 8)⟩,⟨Z1352,(R Z4735 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2255 108),Z5416,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3207 u110 110) u128 128),Z6745,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4296,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1519,(R Z4874 u8 8),Z1519,Z1519⟩,⟨Z2443,(R Z5667 u100 100),Z2443,Z2443⟩,⟨Z3467,Z7050,Z3467,Z3467⟩⟩,⟨⟨(R u80 Z810 80),(R Z4454 u56 56),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5066,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6010,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3716,Z7238,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u8 8),Z7558,(R u1 Z44 1)⟩,⟨Z1139,Z4640,Z1139,Z1139⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5210 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2980 121),(R Z6566 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z4767 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5441 u22 22),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3268,Z6770,Z3268,Z3268⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4330 u22 22) u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1541,(R (R Z4900 u8 8) u56 56),Z1541,Z1541⟩,⟨Z2560,Z5737,Z2560,Z2560⟩,⟨Z3551,Z7092,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z826 80),Z4492,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1788,(R Z5095 u22 22),Z1788,Z1788⟩,⟨(R (R Z2778 u22 22) u38 38),Z6158,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3764,Z7267,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4038 u8 8),(R Z7704 u128 128),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4668,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5294 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6618,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z484,Z4212,Z484,Z484⟩,⟨(R u91 Z1421 91),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2345 46),(R Z5506 u22 22),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩,⟨⟨(R u46 (R u6 Z691 6) 46),(R Z4368 u22 22),(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨(R u27 Z1565 27),(R Z4948 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2581 116),(R Z5847 u56 56),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3595,Z7137,Z3595,Z3595⟩⟩,⟨⟨(R Z905 u22 22),Z4526,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1878 37),Z5118,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2804,(R Z6227 u119 119),Z2804,Z2804⟩,⟨Z3820,Z7343,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7376 u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),(R (R Z4574 u56 56) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R Z5150 u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),Z6494,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z189 u100 100),Z4098,Z7760,(R Z189 u100 100)⟩,⟨Z1307,(R Z4712 u56 56),Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z5371,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u46 Z3166 46),(R Z6703 u119 119),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z560,Z4260,Z560,Z560⟩,⟨(R Z1498 u85 85),(R Z4852 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2426,Z5593,Z2426,Z2426⟩,⟨Z3436,(R Z6876 u119 119),Z3436,Z3436⟩⟩,⟨⟨(R u80 Z759 80),Z4418,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1629 u16 16),Z5039,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2678 116),Z5974,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3658,Z7183,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3986 u8 8),Z7528,(R u65 Z32 65)⟩,⟨(R u116 Z1025 116),Z4612,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1974 37),Z5181,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),(R Z6530 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4134,Z7809,(R Z326 u5 5)⟩,⟨(R u27 Z1365 27),(R Z4751 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2262 108),(R (R Z5421 u22 22) u100 100),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3214,Z6750,Z3214,Z3214⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4304,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1527,(R Z4883 u8 8),Z1527,Z1527⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5693,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3509,Z7057,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z814 80),Z4462,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R Z1734 u38 38),Z5071,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2708 37),(R Z6023 u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3742,Z7245,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u8 8),(R Z7565 u128 128),(R u65 Z65 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4648,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2057,(R Z5221 u22 22),Z2057,Z2057⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6582,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1393 91),(R Z4783 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),(R (R Z5460 u22 22) u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3276,(R Z6778 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z668,(R Z4344 u22 22),Z668,Z668⟩,⟨Z1545,Z4909,Z1545,Z1545⟩,⟨(R Z2564 u52 52),Z5750,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3568,Z7119,Z3568,Z3568⟩⟩,⟨⟨Z830,Z4502,Z830,Z830⟩,⟨(R Z1813 u100 100),Z5102,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2788,(R Z6167 u128 128),Z2788,Z2788⟩,⟨Z3783,Z7284,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4046 u8 8),(R Z7711 u128 128),(R u65 Z125 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z4676,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2117,(R Z5320 u22 22),Z2117,Z2117⟩,⟨(R u57 Z3111 57),(R Z6622 u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z504,Z4226,Z504,Z504⟩,⟨(R u91 Z1425 91),(R Z4813 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5515,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z709 80),Z4378,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1572 27),Z4972,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,Z5851,Z2585,Z2585⟩,⟨Z3613,(R Z7144 u128 128),Z3613,Z3613⟩⟩,⟨⟨Z911,Z4534,Z911,Z911⟩,⟨(R u37 Z1883 37),Z5125,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2827 u56 56),Z6262,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3825,(R Z7351 u119 119),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7395 u119 119),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z4582 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1937 101),Z5159,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2940 121),Z6502,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4108 u56 56),(R Z7767 u128 128),(R Z193 u100 100)⟩,⟨Z1330,(R Z4720 u56 56),Z1330,Z1330⟩,⟨(R u108 Z2200 108),(R Z5399 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u46 Z3174 46),Z6731,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4272,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1503,(R Z4858 u8 8),Z1503,Z1503⟩,⟨Z2430,Z5606,Z2430,Z2430⟩,⟨Z3443,(R (R Z6883 u119 119) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z770,(R Z4432 u100 100),Z770,Z770⟩,⟨Z1659,Z5054,Z1659,Z1659⟩,⟨(R u116 Z2686 116),Z5992,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3666,Z7204,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3992 u8 8) u22 22),Z7534,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u116 Z1035 116),Z4620,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1995 101),(R Z5189 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2956 57),Z6538,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z349,Z4146,(R Z7816 u128 128),Z349⟩,⟨(R u91 Z1379 91),(R Z4756 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z5427 u22 22) u56 56),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3234,Z6756,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z608 80),Z4312,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1531,(R Z4887 u8 8),Z1531,Z1531⟩,⟨(R u57 Z2497 57),Z5705,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3517,Z7063,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z818 80),Z4470,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1760 u100 100),Z5079,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6114,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3749,Z7252,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z88,(R Z4024 u8 8),Z7692,Z88⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4656,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2061,(R Z5248 u100 100),Z2061,Z2061⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6594 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨(R u27 Z1397 27),(R Z4793 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2325 u110 110),(R (R (R Z5469 u22 22) u56 56) u100 100),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3288 u56 56),Z6798,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4354 u22 22) u56 56),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1549,(R Z4917 u56 56),Z1549,Z1549⟩,⟨(R u116 Z2570 116),(R Z5772 u100 100),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3574,(R Z7126 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z859 65),Z4510,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1819,Z5108,Z1819,Z1819⟩,⟨Z2794,Z6178,Z2794,Z2794⟩,⟨Z3792,(R Z7291 u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R Z7730 u119 119),(R u65 Z130 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4684,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2141 u44 44),(R Z5326 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3124 57),(R Z6626 u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z509,Z4236,Z509,Z509⟩,⟨(R u91 Z1429 91),(R Z4820 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2385,(R Z5532 u100 100),Z2385,Z2385⟩,⟨Z3376,(R Z6846 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z739,Z4388,Z739,Z739⟩,⟨(R u91 Z1586 91),Z4989,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z5861,Z2594,Z2594⟩,⟨Z3619,(R Z7151 u128 128),Z3619,Z3619⟩⟩,⟨⟨Z924,Z4542,Z924,Z924⟩,⟨(R u101 Z1890 101),Z5132,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2831 u56 56),(R Z6286 u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3839,Z7357,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z7365,(R u1 Z5 1)⟩,⟨Z933,Z4552,Z933,Z933⟩,⟨(R u101 Z1895 101),(R Z5138 u100 100),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),Z6370,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z162 u8 8),Z4072,Z7738,(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4696 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),(R Z5348 u56 56),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),(R Z6682 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4246,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,(R Z4827 u8 8),Z1470,Z1470⟩,⟨Z2398,Z5569,Z2398,Z2398⟩,⟨Z3385,(R Z6854 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z751 80),Z4400,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1597 91),Z5010,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2623 116),Z5872,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3639,(R Z7171 u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),Z7517,(R u65 Z25 65)⟩,⟨(R u24 Z995 24),Z4596,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1961 37),Z5172,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),Z6515,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4118,(R Z7775 u128 128),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1347,Z4730,Z1347,Z1347⟩,⟨(R u108 Z2250 108),(R Z5413 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3202,Z6739,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z592 80),Z4286,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1512,(R (R Z4867 u8 8) u100 100),Z1512,Z1512⟩,⟨Z2435,Z5650,Z2435,Z2435⟩,⟨Z3462,Z7044,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z807 80),Z4444,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5062,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z5998,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3694,Z7212,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4000 u8 8),Z7543,(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4634 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5204 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2977 121),(R Z6561 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z388 80),Z4156,(R (R Z7852 u119 119) u128 128),(R u80 Z388 80)⟩,⟨(R u91 Z1384 91),(R (R Z4764 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R Z5432 u22 22),Z2276,Z2276⟩,⟨(R (R Z3262 u119 119) u128 128),Z6765,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z628,(R Z4324 u22 22),Z628,Z628⟩,⟨Z1538,(R Z4897 u8 8),Z1538,Z1538⟩,⟨Z2547,(R Z5734 u56 56),Z2547,Z2547⟩,⟨Z3546,Z7086,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z823 80),Z4486,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1773,Z5087,Z1773,Z1773⟩,⟨(R (R Z2774 u38 38) u56 56),Z6140,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3760,Z7262,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4034 u8 8) u56 56),Z7700,(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),Z4664,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2070 57),Z5256,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z3074 u52 52),Z6610,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z480,Z4202,Z480,Z480⟩,⟨(R u27 Z1402 27),(R (R (R Z4803 u8 8) u22 22) u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2339 46),(R (R Z5503 u22 22) u56 56),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3326,Z6829,Z3326,Z3326⟩⟩,⟨⟨(R u6 Z688 6),(R Z4362 u22 22),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1559 27),Z4930,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2578 116),(R Z5813 u56 56),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩,⟨⟨Z892,Z4520,Z892,Z892⟩,⟨(R (R Z1842 u44 44) u52 52),Z5113,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2801,Z6222,Z2801,Z2801⟩,⟨Z3816,Z7315,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,Z7372,(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R Z4564 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z5145,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z6390,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z167 u8 8),Z4088,Z7745,(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4706,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R Z5359 u56 56),Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z6688 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4254 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),(R Z4838 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2414,(R Z5583 u56 56),Z2414,Z2414⟩,⟨Z3432,(R Z6861 u119 119),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z755 80),Z4412,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u24 Z1615 24),Z5034,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2674 116),Z5960,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3645,Z7178,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3980 u8 8),Z7522,(R u65 Z29 65)⟩,⟨(R Z1013 u52 52),(R Z4606 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1971 37),Z5176,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z6523,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4128,(R Z7794 u119 119),(R (R Z322 u5 5) u8 8)⟩,⟨Z1355,(R (R Z4736 u8 8) u22 22),Z1355,Z1355⟩,⟨(R u108 Z2256 108),Z5417,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z6746 u119 119),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4298 u56 56),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R Z1524 u22 22),(R Z4876 u8 8),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u46 Z2449 46),Z5688,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3491,(R Z7051 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z811 80),(R Z4456 u56 56),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1712,Z5067,Z1712,Z1712⟩,⟨Z2700,Z6018,Z2700,Z2700⟩,⟨Z3718,Z7239,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u8 8) u100 100),(R Z7559 u119 119),(R u1 Z45 1)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4642,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5216 u22 22),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R Z6568 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),(R Z4776 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5443 u22 22),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3270,Z6771,Z3270,Z3270⟩⟩,⟨⟨Z647,(R (R Z4332 u22 22) u100 100),Z647,Z647⟩,⟨Z1542,(R Z4902 u8 8),Z1542,Z1542⟩,⟨Z2561,(R Z5747 u56 56),Z2561,Z2561⟩,⟨Z3563,(R Z7093 u119 119),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z827 80),Z4496,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1789,(R (R Z5098 u22 22) u56 56),Z1789,Z1789⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6162 u119 119),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3775,Z7269,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u8 8),Z7707,(R u65 Z116 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z4670,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R u121 Z2102 121),Z5295,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3105,Z6619,Z3105,Z3105⟩⟩,⟨⟨Z497,Z4220,Z497,Z497⟩,⟨(R u91 Z1422 91),(R (R Z4810 u8 8) u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2348 46),(R Z5507 u22 22),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3341,Z6836,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z698 80),Z4370,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1566 27),(R Z4953 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2582 116),(R Z5848 u56 56),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3602,Z7140,Z3602,Z3602⟩⟩,⟨⟨(R Z906 u22 22),Z4528,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1879 37),Z5120,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,Z6238,Z2805,Z2805⟩,⟨Z3822,Z7345,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,Z7389,(R u1 Z17 1)⟩,⟨(R u91 Z967 91),(R (R Z4576 u56 56) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1904 101),(R (R Z5153 u56 56) u100 100),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2935 121),Z6496,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z190 u100 100),Z4100,(R Z7761 u119 119),(R Z190 u100 100)⟩,⟨Z1324,(R Z4714 u56 56),Z1324,Z1324⟩,⟨(R Z2195 u44 44),Z5372,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u46 Z3170 46),(R Z6704 u119 119),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z565,Z4264,Z565,Z565⟩,⟨(R Z1499 u85 85),(R (R Z4855 u8 8) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,Z5595,Z2427,Z2427⟩,⟨Z3437,(R Z6877 u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z760 80),Z4420,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1635 80),Z5040,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2680 116),Z5986,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3660,Z7185,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u8 8),(R Z7529 u119 119),(R u65 Z33 65)⟩,⟨Z1029,Z4614,Z1029,Z1029⟩,⟨(R u101 Z1985 101),Z5182,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2953 57),(R Z6532 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,Z4136,(R Z7810 u119 119),Z334⟩,⟨(R u27 Z1374 27),(R Z4752 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2265 108),(R Z5422 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3219,Z6753,Z3219,Z3219⟩⟩,⟨⟨Z605,Z4306,Z605,Z605⟩,⟨Z1528,(R Z4884 u8 8),Z1528,Z1528⟩,⟨(R u80 Z2470 80),Z5696,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3512,Z7058,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z815 80),Z4464,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1735 u38 38),(R Z5073 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6024 u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3743,(R Z7247 u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u8 8),(R (R Z7566 u119 119) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4650,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2058 u100 100),Z5228,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6590,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z4784 u8 8) u22 22),Z1394,Z1394⟩,⟨(R u101 Z2317 101),(R Z5461 u22 22),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3277,Z6795,Z3277,Z3277⟩⟩,⟨⟨Z669,(R Z4346 u22 22),Z669,Z669⟩,⟨Z1546,Z4910,Z1546,Z1546⟩,⟨(R Z2565 u52 52),Z5751,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3569,Z7120,Z3569,Z3569⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4504,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1814 u100 100),Z5103,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,(R Z6168 u128 128),Z2790,Z2790⟩,⟨Z3784,(R Z7285 u119 119),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4048 u8 8),Z7724,(R u65 Z126 65)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4678 u56 56),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u46 Z2122 46),(R (R Z5323 u22 22) u56 56),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z3112 57),(R Z6623 u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z506,Z4228,Z506,Z506⟩,⟨(R u91 Z1426 91),(R Z4814 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z5519,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3372,Z6840,Z3372,Z3372⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4380,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1580 91),Z4978,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2586,Z5852,Z2586,Z2586⟩,⟨Z3614,Z7147,Z3614,Z3614⟩⟩,⟨⟨Z914,Z4536,Z914,Z914⟩,⟨(R u37 Z1885 37),Z5127,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2828 u56 56),Z6274,(R Z2828 u56 56),(R Z2828 u56 56)⟩,⟨Z3830,(R Z7352 u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7396 u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R Z4584 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1957 u70 70) u110 110),(R Z5161 u56 56),(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R u121 Z2941 121),Z6503,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4110,(R (R Z7768 u119 119) u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1331,Z4722,Z1331,Z1331⟩,⟨(R u108 Z2201 108),Z5400,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u46 Z3175 46),Z6732,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4276 u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1504,(R (R Z4861 u8 8) u100 100),Z1504,Z1504⟩,⟨Z2431,Z5630,Z2431,Z2431⟩,⟨Z3446,Z7037,Z3446,Z3446⟩⟩,⟨⟨Z776,Z4434,Z776,Z776⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5056,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2688 116),Z5993,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3668,Z7205,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3994 u8 8),Z7536,(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z4622,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1997 101),Z5190,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2973 121),Z6540,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z350,Z4148,(R (R Z7817 u119 119) u128 128),Z350⟩,⟨(R u91 Z1380 91),(R (R Z4758 u8 8) u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R Z5428 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3253,Z6759,Z3253,Z3253⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4314 u22 22),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1533,(R Z4888 u8 8),Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R Z5710 u100 100),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3519,Z7065,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z819 80),Z4472,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1761 u100 100),Z5081,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2732 101),Z6130,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3750,Z7254,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4026 u8 8),Z7694,(R u1 Z89 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4658 u56 56),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2062 u100 100),Z5251,(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6595 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨(R u27 Z1398 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2330 46),(R (R Z5484 u22 22) u56 56),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z678 46),(R (R Z4355 u22 22) u56 56),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1550,Z4918,Z1550,Z1550⟩,⟨(R u116 Z2571 116),(R Z5773 u100 100),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3575,(R Z7127 u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z866 65),Z4512,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1822,Z5109,Z1822,Z1822⟩,⟨Z2795,Z6194,Z2795,Z2795⟩,⟨Z3810,(R (R Z7292 u119 119) u128 128),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z139,(R Z4062 u22 22),(R Z7731 u128 128),Z139⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4686,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2145 108),Z5329,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3132 121),(R Z6627 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z510,(R Z4238 u56 56),Z510,Z510⟩,⟨Z1446,(R Z4821 u8 8),Z1446,Z1446⟩,⟨Z2388,(R Z5544 u100 100),Z2388,Z2388⟩,⟨Z3378,(R Z6847 u128 128),Z3378,Z3378⟩⟩,⟨⟨Z742,Z4392,Z742,Z742⟩,⟨(R u91 Z1590 91),Z4995,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z5862,Z2606,Z2606⟩,⟨Z3620,Z7164,Z3620,Z3620⟩⟩,⟨⟨Z927,Z4544,Z927,Z927⟩,⟨(R u101 Z1891 101),Z5133,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2897 116),Z6358,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3841,Z7359,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,Z7367,(R u1 Z6 1)⟩,⟨Z934,(R Z4556 u100 100),Z934,Z934⟩,⟨(R u101 Z1896 101),Z5140,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2924 57),Z6371,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z163 u8 8),Z4078,(R Z7739 u119 119),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4698,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2159 108),Z5350,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),(R Z6683 u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4248,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1476,(R Z4831 u8 8),Z1476,Z1476⟩,⟨Z2401,Z5572,Z2401,Z2401⟩,⟨Z3388,(R Z6855 u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z752 80),Z4404,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1598 91),Z5011,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2624 116),Z5923,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3641,(R (R Z7172 u119 119) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),Z7519,(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),Z4598,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1962 37),Z5173,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,Z6516,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4120,Z7788,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1350,Z4732,Z1350,Z1350⟩,⟨(R u108 Z2252 108),(R Z5414 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6740,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z593,Z4288,Z593,Z593⟩,⟨Z1513,(R Z4869 u8 8),Z1513,Z1513⟩,⟨(R u46 Z2437 46),(R Z5659 u56 56),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3463,Z7045,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z808 80),Z4448,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5064,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z5999,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3696,(R Z7213 u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4004 u8 8),(R Z7544 u119 119),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4636 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5208 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),(R Z6562 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z397 80),Z4162,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u91 Z1385 91),(R Z4765 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z5439 u22 22) u56 56),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3265,Z6768,Z3265,Z3265⟩⟩,⟨⟨(R Z640 u5 5),(R Z4326 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,(R (R Z4898 u8 8) u56 56),Z1539,Z1539⟩,⟨Z2548,Z5735,Z2548,Z2548⟩,⟨Z3547,Z7087,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z824 80),Z4488,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1786,(R Z5091 u22 22),Z1786,Z1786⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6150,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3762,(R Z7263 u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4035 u8 8) u56 56),Z7702,(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),Z4666,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2093 121),Z5278,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6612,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z481,Z4204,Z481,Z481⟩,⟨(R u27 Z1403 27),(R (R Z4806 u8 8) u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2341 46),(R (R Z5504 u22 22) u56 56),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3331,Z6830,Z3331,Z3331⟩⟩,⟨⟨(R u46 (R u6 Z689 6) 46),(R Z4364 u22 22),(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨(R u27 Z1560 27),Z4935,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2579 116),(R Z5833 u56 56),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3591,(R Z7135 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z898,Z4522,Z898,Z898⟩,⟨(R (R Z1843 u44 44) u52 52),Z5114,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2802,(R Z6225 u119 119),Z2802,Z2802⟩,⟨Z3817,(R Z7318 u119 119),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,Z7374,(R u1 Z11 1)⟩,⟨(R u27 Z945 27),(R Z4568 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z5146,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R Z6394 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z184,Z4094,(R Z7746 u119 119),Z184⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4708,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2185,Z5366,Z2185,Z2185⟩,⟨Z3155,(R Z6701 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z557 91),(R Z4256 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),(R (R Z4845 u8 8) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2418,Z5584,Z2418,Z2418⟩,⟨Z3433,(R Z6862 u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z757 80),Z4414,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u24 Z1621 24),Z5036,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2675 116),Z5962,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3653,Z7179,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u8 8),Z7523,(R u65 Z30 65)⟩,⟨Z1018,(R Z4608 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1972 37),Z5177,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),Z6524,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4130 u22 22),(R Z7795 u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨Z1356,(R Z4737 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2259 108),(R Z5418 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z6747 u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4300 u56 56),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1525 u22 22),(R Z4881 u8 8),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5689 u56 56),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3495,(R Z7052 u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z812 80),Z4458,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1726,(R Z5069 u56 56),Z1726,Z1726⟩,⟨(R u37 Z2703 37),(R Z6021 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3719,Z7240,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u8 8) u100 100),(R Z7560 u128 128),(R u65 Z63 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4644,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2047,(R Z5217 u22 22),Z2047,Z2047⟩,⟨(R u121 Z2982 121),Z6570,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4174 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),(R Z4777 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R Z5452 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3271,Z6776,Z3271,Z3271⟩⟩,⟨⟨Z665,(R Z4336 u22 22),Z665,Z665⟩,⟨Z1543,(R Z4903 u8 8),Z1543,Z1543⟩,⟨(R Z2562 u52 52),(R Z5748 u56 56),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3564,(R Z7094 u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z828 80),(R Z4498 u56 56),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1791,(R Z5100 u22 22),Z1791,Z1791⟩,⟨Z2781,(R Z6165 u128 128),Z2781,Z2781⟩,⟨Z3776,(R Z7270 u119 119),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u8 8),Z7709,(R u65 Z117 65)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z4672,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨(R u121 Z2106 121),Z5296,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),Z6620,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z498,Z4222,Z498,Z498⟩,⟨(R u91 Z1423 91),(R (R Z4811 u8 8) u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z5508 u22 22),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3352,(R Z6837 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z700 80),Z4372,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1570 27),(R (R Z4962 u22 22) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2583 116),(R Z5849 u56 56),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3603,Z7142,Z3603,Z3603⟩⟩,⟨⟨(R Z909 u22 22),Z4530,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1880 37),(R Z5123 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2819,Z6254,Z2819,Z2819⟩,⟨Z3823,Z7348,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R Z7390 u119 119),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z971 91),(R Z4578 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1932 101),(R Z5155 u100 100),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2937 121),Z6498,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z191 u100 100),Z4104,(R Z7762 u128 128),(R Z191 u100 100)⟩,⟨Z1328,(R Z4716 u56 56),Z1328,Z1328⟩,⟨(R u108 Z2197 108),Z5383,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u46 Z3172 46),(R Z6706 u128 128),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z567,Z4268,Z567,Z567⟩,⟨Z1500,(R Z4856 u8 8),Z1500,Z1500⟩,⟨Z2428,Z5596,Z2428,Z2428⟩,⟨Z3439,(R Z6881 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z765,Z4426,Z765,Z765⟩,⟨(R u80 Z1644 80),Z5041,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2682 116),Z5989,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3661,(R Z7186 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3990 u8 8) u22 22),(R Z7530 u128 128),(R u65 Z34 65)⟩,⟨(R u116 Z1030 116),Z4616,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1986 101),(R Z5187 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2954 57),Z6534,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z347,Z4138,(R Z7811 u128 128),Z347⟩,⟨(R u27 Z1377 27),(R (R Z4753 u8 8) u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),(R Z5424 u22 22),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3221,Z6754,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z606 108),Z4308,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1529,(R (R Z4885 u8 8) u56 56),Z1529,Z1529⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5699,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3514,Z7059,Z3514,Z3514⟩⟩,⟨⟨(R u80 Z816 80),Z4466,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1737 u38 38),Z5076,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),(R Z6026 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3746,Z7248,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u8 8),Z7688,(R u65 Z70 65)⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨(R Z2059 u100 100),Z5235,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6592,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4180,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),(R Z4785 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),(R Z5462 u22 22),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3280,Z6796,Z3280,Z3280⟩⟩,⟨⟨Z670,(R Z4348 u22 22),Z670,Z670⟩,⟨Z1547,Z4912,Z1547,Z1547⟩,⟨(R Z2567 u52 52),Z5752,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3570,Z7123,Z3570,Z3570⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4506,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1815 u100 100),Z5106,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2792,Z6170,Z2792,Z2792⟩,⟨Z3786,(R Z7286 u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R Z7725 u119 119),(R u65 Z127 65)⟩,⟨(R u24 Z1206 24),(R Z4680 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u46 Z2134 46),(R Z5324 u22 22),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z3118 57),(R Z6624 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z507,Z4230,Z507,Z507⟩,⟨(R u91 Z1427 91),(R (R Z4816 u8 8) u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z5526,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3373,Z6843,Z3373,Z3373⟩⟩,⟨⟨Z724,(R Z4382 u100 100),Z724,Z724⟩,⟨(R u91 Z1584 91),Z4979,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2587,(R Z5858 u56 56),Z2587,Z2587⟩,⟨Z3616,Z7149,Z3616,Z3616⟩⟩,⟨⟨Z920,(R Z4538 u56 56),Z920,Z920⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5128 u100 100),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2829 u56 56),Z6282,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3833,Z7353,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,(R (R Z7397 u119 119) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R Z4586 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1958,Z5162,Z1958,Z1958⟩,⟨(R u121 Z2942 121),Z6504,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4112,Z7771,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1332,Z4724,Z1332,Z1332⟩,⟨(R u108 Z2203 108),Z5401,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u46 Z3178 46),Z6734,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z589 u44 44),Z4278,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1506,(R (R Z4862 u8 8) u100 100),Z1506,Z1506⟩,⟨Z2432,(R Z5634 u56 56),Z2432,Z2432⟩,⟨Z3447,Z7039,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z804 80),Z4436,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5058 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2691 116),Z5994,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3670,Z7206,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3995 u8 8),(R Z7537 u119 119),(R u1 Z38 1)⟩,⟨(R u21 Z1053 21),Z4624,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1999 101),Z5191,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2974 121),Z6550,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z352,(R Z4150 u100 100),(R Z7846 u119 119),Z352⟩,⟨(R u91 Z1381 91),(R Z4759 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z5429 u22 22),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6761,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4316 u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1535,(R Z4889 u8 8),Z1535,Z1535⟩,⟨(R u121 Z2525 121),(R Z5715 u100 100),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3524,(R Z7066 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z820 80),(R Z4476 u100 100),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1762 u100 100),(R Z5084 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2734 101),Z6134,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3754,(R Z7255 u119 119),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u8 8),(R Z7695 u119 119),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),(R Z4659 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2063 u100 100),Z5252,(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6596 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z472,Z4188,Z472,Z472⟩,⟨(R u27 Z1399 27),(R Z4796 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2332 46),(R (R Z5490 u22 22) u56 56),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4356 u22 22) u56 56),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1551,Z4919,Z1551,Z1551⟩,⟨Z2573,(R (R Z5784 u56 56) u100 100),Z2573,Z2573⟩,⟨Z3577,Z7128,Z3577,Z3577⟩⟩,⟨⟨Z883,(R Z4514 u100 100),Z883,Z883⟩,⟨Z1825,Z5110,Z1825,Z1825⟩,⟨Z2797,Z6198,Z2797,Z2797⟩,⟨Z3811,Z7309,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,(R Z4064 u22 22),(R (R Z7732 u119 119) u128 128),Z141⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4688,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2147 108),Z5333,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3136 121),(R Z6628 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z511,(R Z4240 u56 56),Z511,Z511⟩,⟨Z1447,(R (R Z4822 u8 8) u56 56),Z1447,Z1447⟩,⟨Z2389,(R Z5550 u100 100),Z2389,Z2389⟩,⟨Z3380,Z6848,Z3380,Z3380⟩⟩,⟨⟨(R Z745 u16 16),Z4394,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1591 91),Z4997,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2615 u52 52),(R Z5869 u56 56),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3632,(R Z7165 u119 119),Z3632,Z3632⟩⟩,⟨⟨Z930,Z4546,Z930,Z930⟩,⟨(R u101 Z1892 101),Z5135,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z2909 u88 88) u119 119) u128 128),Z6362,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨Z3854,(R Z7360 u119 119),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R Z7368 u119 119),(R u1 Z7 1)⟩,⟨Z935,(R Z4560 u100 100),Z935,Z935⟩,⟨(R u101 Z1897 101),Z5141,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),Z6372,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z164 u8 8),Z4080,(R Z7740 u128 128),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4700,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2163,Z5357,Z2163,Z2163⟩,⟨(R u121 Z3144 121),(R Z6684 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4250,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1483,(R (R Z4834 u8 8) u56 56),Z1483,Z1483⟩,⟨Z2403,Z5575,Z2403,Z2403⟩,⟨Z3390,Z6858,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z753 80),(R Z4408 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1603,Z5027,Z1603,Z1603⟩,⟨(R u116 Z2630 116),(R Z5946 u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3642,Z7174,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3978 u8 8),(R Z7520 u119 119),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z4600,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1969 37),(R Z5174 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),Z6521,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z300,Z4122,(R Z7789 u119 119),Z300⟩,⟨Z1351,(R Z4733 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2253 108),Z5415,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3206 u128 128),Z6743,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 Z595 108),Z4292,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1516,(R (R Z4872 u8 8) u56 56),Z1516,Z1516⟩,⟨(R u46 Z2438 46),(R Z5666 u100 100),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3465,Z7048,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z809 80),Z4452,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5065,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6000,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3708,(R Z7214 u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u8 8),(R Z7545 u128 128),(R u1 Z43 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4638,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5209 u22 22),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2979 121),(R Z6564 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4164,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u91 Z1387 91),(R Z4766 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z5440 u22 22),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3267,Z6769,Z3267,Z3267⟩⟩,⟨⟨(R Z642 u5 5),(R Z4328 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1540,(R (R Z4899 u8 8) u56 56),Z1540,Z1540⟩,⟨Z2558,Z5736,Z2558,Z2558⟩,⟨Z3550,Z7090,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z825 80),Z4490,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1787,(R Z5093 u22 22),Z1787,Z1787⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6151,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3763,(R Z7264 u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4036 u8 8) u56 56),(R Z7703 u119 119),(R u1 Z101 1)⟩,⟨(R u21 Z1164 21),Z4667,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2096 121),Z5285,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6617,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z483,Z4210,Z483,Z483⟩,⟨(R u27 Z1404 27),(R (R Z4808 u8 8) u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2342 46),(R (R Z5505 u22 22) u56 56),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3337,Z6831,Z3337,Z3337⟩⟩,⟨⟨(R u46 Z690 46),(R Z4366 u22 22),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1564 27),Z4945,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2580 116),Z5840,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3593,(R Z7136 u128 128),Z3593,Z3593⟩⟩,⟨⟨(R Z904 u22 22),Z4524,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5115,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2803,(R Z6226 u119 119),Z2803,Z2803⟩,⟨Z3818,(R Z7319 u128 128),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R Z7375 u119 119),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),(R Z4572 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z5147,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R Z6398 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z188,Z4096,(R Z7747 u128 128),Z188⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4710 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),(R Z5369 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,(R Z6702 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z558 91),Z4258,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,(R Z4847 u8 8),Z1496,Z1496⟩,⟨Z2425,Z5591,Z2425,Z2425⟩,⟨Z3434,Z6875,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u24 Z1624 24),(R Z5038 u56 56),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u116 Z2677 116),Z5966,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3654,Z7180,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u8 8),Z7526,(R u65 Z31 65)⟩,⟨(R u116 Z1019 116),Z4610,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1973 37),Z5180,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R Z6525 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4132 u22 22),(R (R Z7796 u119 119) u128 128),(R (R Z324 u5 5) u8 8)⟩,⟨Z1357,(R Z4744 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2261 108),(R Z5419 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z603 80),Z4302,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1526 u22 22),(R Z4882 u8 8),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2466 108),Z5690,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3508,Z7054,Z3508,Z3508⟩⟩,⟨⟨(R u80 Z813 80),Z4460,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1733 u38 38),Z5070,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2706 37),(R Z6022 u119 119),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3722,Z7243,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u8 8),(R Z7564 u119 119),(R u65 Z64 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4646,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2053,(R (R Z5218 u22 22) u56 56),Z2053,Z2053⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6572,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4175 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R Z4782 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R Z5457 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3274,(R Z6777 u119 119),Z3274,Z3274⟩⟩,⟨⟨Z666,(R Z4342 u22 22),Z666,Z666⟩,⟨Z1544,(R Z4906 u22 22),Z1544,Z1544⟩,⟨(R Z2563 u52 52),(R Z5749 u56 56),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3566,Z7118,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z829 80),(R Z4500 u56 56),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R Z1812 u100 100),(R Z5101 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2783,(R Z6166 u128 128),Z2783,Z2783⟩,⟨Z3780,(R Z7271 u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4044 u8 8),(R Z7710 u119 119),(R u65 Z118 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z4674,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2112,(R Z5313 u22 22),Z2112,Z2112⟩,⟨(R u57 Z3110 57),(R Z6621 u119 119),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z501,Z4224,Z501,Z501⟩,⟨(R u91 Z1424 91),(R (R Z4812 u8 8) u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5512,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3353,(R Z6838 u128 128),Z3353,Z3353⟩⟩,⟨⟨Z703,Z4376,Z703,Z703⟩,⟨(R u27 Z1571 27),Z4968,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2584,Z5850,Z2584,Z2584⟩,⟨Z3604,(R Z7143 u119 119),Z3604,Z3604⟩⟩,⟨⟨Z910,Z4532,Z910,Z910⟩,⟨(R u37 Z1882 37),Z5124,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2824,Z6258,Z2824,Z2824⟩,⟨Z3824,Z7350,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R Z7391 u128 128),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R Z4580 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1934 101),Z5158,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2939 121),Z6501,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4106 u56 56),(R Z7766 u119 119),(R Z192 u100 100)⟩,⟨Z1329,(R Z4718 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2198 108),Z5388,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3173,(R (R Z6710 u119 119) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R Z586 u16 16),Z4270,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1501,(R Z4857 u8 8),Z1501,Z1501⟩,⟨Z2429,(R Z5604 u56 56),Z2429,Z2429⟩,⟨Z3441,(R Z6882 u128 128),Z3441,Z3441⟩⟩,⟨⟨Z768,Z4428,Z768,Z768⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5052 u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2684 116),Z5990,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3663,(R Z7187 u128 128),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3991 u8 8) u22 22),Z7531,Z35⟩,⟨(R u116 Z1031 116),Z4618,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1988 101),(R Z5188 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2955 57),Z6536,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z348,Z4140,(R Z7815 u119 119),Z348⟩,⟨(R u91 Z1378 91),(R Z4754 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5425 u22 22),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3233,Z6755,Z3233,Z3233⟩⟩,⟨⟨(R u108 Z607 108),Z4310,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1530,(R Z4886 u8 8),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z5700,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3515,Z7060,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z817 80),Z4468,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1759 u100 100),Z5077,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 Z2714 37),(R Z6028 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3747,Z7249,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u8 8),Z7689,(R u65 Z71 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4654,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2060 u100 100),Z5240,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6593 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4182,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),(R Z4786 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R Z5463 u22 22),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3283,Z6797,Z3283,Z3283⟩⟩,⟨⟨Z671,(R Z4352 u22 22),Z671,Z671⟩,⟨Z1548,Z4914,Z1548,Z1548⟩,⟨(R u116 Z2568 116),(R (R Z5770 u56 56) u100 100),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3572,Z7125,Z3572,Z3572⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4508,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1817,Z5107,Z1817,Z1817⟩,⟨Z2793,Z6171,Z2793,Z2793⟩,⟨Z3789,(R Z7290 u119 119),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R Z7726 u128 128),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z4682,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u46 Z2135 46),(R Z5325 u22 22),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z3123 57),(R Z6625 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z508,Z4232,Z508,Z508⟩,⟨(R u91 Z1428 91),(R Z4819 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z5529,Z2382,Z2382⟩,⟨Z3375,Z6845,Z3375,Z3375⟩⟩,⟨⟨Z735,(R Z4384 u100 100),Z735,Z735⟩,⟨(R u91 Z1585 91),Z4984,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,Z5860,Z2592,Z2592⟩,⟨Z3618,(R Z7150 u119 119),Z3618,Z3618⟩⟩,⟨⟨Z921,(R Z4540 u56 56),Z921,Z921⟩,⟨(R u101 Z1889 101),Z5131,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),(R Z6285 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3835,Z7354,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3892,Z7512,(R u65 Z23 65)⟩,⟨Z985,(R Z4588 u100 100),Z985,Z985⟩,⟨(R u37 Z1959 37),Z5163,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),Z6513,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4114,Z7773,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1344,Z4726,Z1344,Z1344⟩,⟨(R u108 Z2205 108),Z5402,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3180,Z6737,Z3180,Z3180⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4280,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1507,(R (R (R Z4864 u8 8) u56 56) u100 100),Z1507,Z1507⟩,⟨Z2433,Z5636,Z2433,Z2433⟩,⟨Z3449,Z7042,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z805 80),Z4438,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5059,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z5995,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3689,Z7207,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u8 8),(R Z7538 u128 128),(R u1 Z39 1)⟩,⟨(R u21 Z1060 21),Z4626,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R Z2009 u119 119),Z5192,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z2975 121),Z6558,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4152 u100 100),(R Z7847 u128 128),(R u80 Z384 80)⟩,⟨(R u91 Z1382 91),(R Z4761 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5430 u22 22),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6762 u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z618,(R Z4318 u22 22),Z618,Z618⟩,⟨Z1536,(R (R Z4890 u8 8) u56 56),Z1536,Z1536⟩,⟨Z2537,(R Z5716 u100 100),Z2537,Z2537⟩,⟨Z3525,(R Z7067 u128 128),Z3525,Z3525⟩⟩,⟨⟨(R u80 Z821 80),Z4480,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1763,Z5085,Z1763,Z1763⟩,⟨Z2753,Z6136,Z2753,Z2753⟩,⟨Z3756,(R Z7256 u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u8 8),(R Z7696 u128 128),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),(R Z4660 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2064,Z5253,Z2064,Z2064⟩,⟨Z3052,(R Z6598 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z475,Z4192,Z475,Z475⟩,⟨(R u27 Z1400 27),(R (R Z4799 u8 8) u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2333 46),(R (R Z5499 u22 22) u56 56),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3321,(R Z6804 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u46 (R u6 Z680 6) 46),(R Z4358 u22 22),(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨Z1553,(R Z4922 u22 22),Z1553,Z1553⟩,⟨Z2574,(R Z5788 u100 100),Z2574,Z2574⟩,⟨Z3578,Z7129,Z3578,Z3578⟩⟩,⟨⟨Z885,(R Z4516 u100 100),Z885,Z885⟩,⟨Z1831,(R Z5111 u56 56),Z1831,Z1831⟩,⟨Z2799,Z6202,Z2799,Z2799⟩,⟨Z3813,Z7310,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z157,Z4066,Z7733,Z157⟩,⟨Z1254,Z4690,Z1254,Z1254⟩,⟨Z2152,Z5338,Z2152,Z2152⟩,⟨(R u121 Z3137 121),Z6678,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z512,Z4242,Z512,Z512⟩,⟨(R u21 Z1455 21),(R Z4823 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2391,Z5553,Z2391,Z2391⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),Z4396,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1592 91),Z5000,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),(R Z5870 u56 56),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3633,(R Z7166 u128 128),Z3633,Z3633⟩⟩,⟨⟨Z931,Z4548,Z931,Z931⟩,⟨(R u101 Z1893 101),Z5136,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2915 57),Z6364,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3858,(R Z7361 u128 128),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34785 ok34785)
