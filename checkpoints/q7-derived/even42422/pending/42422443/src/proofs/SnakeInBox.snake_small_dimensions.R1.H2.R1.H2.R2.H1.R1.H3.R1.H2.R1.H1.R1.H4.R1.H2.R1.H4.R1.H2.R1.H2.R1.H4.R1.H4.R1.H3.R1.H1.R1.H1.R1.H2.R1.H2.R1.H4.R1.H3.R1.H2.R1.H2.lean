import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s35789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 1008913531800387648) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 806241101328810020) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918533) (lf 96767761055776) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740061028098481635332) (lf 3342667) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 7084261378811794538524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 16577822828) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 7674737355146901635140) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 702645114081869848) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 1080950780041494558) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 8781289767206029213708) (lf 1925315) (lf 1925315)) (lf 16174948529)) (node (node (lf 10404368998033204142098) (lf 107212987891742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 936847137911209992) (lf 1515699) (lf 1515699)) (node (lf 1098995421161226388) (lf 96766553096206) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980599003))) (node (node (node (lf 1204363) (lf 3178785) (lf 1204363) (lf 1204363)) (node (lf 15100813471) (lf 1144024269602144328) (lf 15100813471) (lf 15100813471)) (node (lf 4362592303) (lf 1112496871911751728) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 8707800039481580060704) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171595) (lf 3514795) (lf 1171595) (lf 1171595)) (node (lf 101716705222821) (lf 756690507358601244) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 7305550239107557474312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574827) (lf 129756331606096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703087) (lf 1134999473396580392) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 8707583855704349605900) (lf 7449731143) (lf 7449731143)) (lf 2023635)) (node (node (lf 18143888187405) (lf 1080971124227833896) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543157) (lf 1112492471449255948) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 84672327663636) (lf 15101239497) (lf 15101239497)) (lf 139105067180221))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 1144031966183538774) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 7674737337554715590692) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805698701) (lf 3309935) (lf 10805698701) (lf 10805698701)) (node (lf 401421) (lf 8265042150715703230492) (lf 401421) (lf 401421)) (node (lf 13490512069) (lf 87970057289736) (lf 13490512069) (lf 13490512069)) (lf 9372026984762366017710)) (node (node (lf 14429659287) (lf 954848892238331932) (lf 14429659287) (lf 14429659287)) (node (lf 16174817457) (lf 1080966173204283450) (lf 16174817457) (lf 16174817457)) (node (lf 1513271052884099144) (lf 7305757406889440149516) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 7852564565)) (node (node (lf 846764701413228692) (lf 107214061633582) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864792845361676440) (lf 1112492471583473678) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14698569883) (lf 114359142055956) (lf 14698569883) (lf 14698569883)) (lf 17114833089))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 1144039662764933220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 936857586157355078) (lf 12953559225) (lf 12953559225)) (node (lf 1080990369708572840) (lf 8707755012281399296048) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14027071625) (lf 3473785) (lf 14027071625) (lf 14027071625)) (node (lf 7315169293) (lf 9298185919634883772444) (lf 7315169293) (lf 7315169293)) (node (lf 14027399305) (lf 7674728314962298044424) (lf 14027399305) (lf 14027399305)) (lf 132507192107217)) (node (node (lf 88520954929301) (lf 1144021518205829148) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 1144046255204139120) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 8781713105571002810380) (lf 14430134419) (lf 14430134419)) (lf 2023639)) (node (node (lf 88521357615247) (lf 878307492936286266) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124085) (lf 1062930883906732052) (lf 4094124085) (lf 4094124085)) (node (lf 12913288357932064948254) (lf 107762474844186) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3326211)))) (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 1080971125838446656) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 1112496871106445348) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604257418382426148) (lf 103364830920736) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9740205152083657170948) (lf 3260753) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 5460866824533992112136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194661) (lf 114362363281476) (lf 7584194661) (lf 7584194661))) (node (node (lf 15944596496403) (lf 878297595049787416) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403519221903) (lf 7084360464600666636328) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 81373255860236) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 958547)) (node (node (lf 6862900449933387776138) (lf 878297596123529256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023609) (lf 9127780360) (lf 2023609) (lf 2023609)) (node (lf 12618104419007622332438) (lf 103363622961166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816699))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 1035944475614822484) (lf 15100813469) (lf 15100813469)) (node (lf 8523341883) (lf 12013928496) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 7305703376888051138596) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10537246853) (lf 3457381) (lf 10537246853) (lf 10537246853)) (node (lf 12416524453) (lf 8264925057125391384604) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 6936642379230459625480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 61030076833839)) (node (node (lf 117110136348821) (lf 711654512359882780) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477609) (lf 9297996778346138517550) (lf 4362477609) (lf 4362477609)) (node (lf 7449731087) (lf 7305649320498383061004) (lf 7449731087) (lf 7449731087)) (lf 1859795)) (node (node (lf 88521223397525) (lf 878300895061114926) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543145) (lf 936847138179645452) (lf 4362543145) (lf 4362543145)) (node (lf 123159665344712) (lf 6936714443421567451156) (lf 123159665344712) (lf 123159665344712)) (lf 139104664527037))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969251) (lf 1080987068958376032) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221944865) (lf 1112518862949941308) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870067985174806694) (lf 8707800041680603316260) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879440521) (lf 3457393) (lf 11879440521) (lf 11879440521)) (node (lf 892965) (lf 8855392004271011168284) (lf 892965) (lf 892965)) (node (lf 14027399367) (lf 6936714436824497684488) (lf 14027399367) (lf 14027399367)) (lf 9372022478413690945710)) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 1144016568390189114) (lf 483379) (lf 483379)) (node (lf 15101206729) (lf 7305793435686459179020) (lf 15101206729) (lf 15101206729)) (lf 16980549845)) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 16577052686) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620443) (lf 6493974574551758274586) (lf 8523620443) (lf 8523620443)) (lf 16980517089))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 16577511494) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 130853695766576) (lf 1925227) (lf 1925227))) (node (node (lf 936836692953890952) (lf 3219847) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3288719375) (lf 1080949680529866780) (lf 3288719375) (lf 3288719375)) (node (lf 876635) (lf 8707754990291166740488) (lf 876635) (lf 876635)) (lf 16175194289)) (node (node (lf 101715631349909) (lf 878300893987373086) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 806221308240166920) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 7231817309306648477710) (lf 64327135043605) (lf 64327135043605)) (lf 206716307161144)) (node (node (lf 7010483411371519295630) (lf 1008913531397734458) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860061) (lf 846775146571595802) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843409) (lf 114359544709146) (lf 1843409) (lf 1843409)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225560) (lf 954873085252239432) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971869) (lf 11006271524) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676963) (lf 7674728328156437577760) (lf 15906676963) (lf 15906676963))) (node (node (lf 11342520453) (lf 3391829) (lf 11342520453) (lf 11342520453)) (node (lf 10920688686960707141640) (lf 9371657643955939688476) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7822338331541218279556) (lf 6936606350433440595976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091621) (lf 130855037943876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176731410598) (lf 8855274917277769089064) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480325) (lf 84671790792716) (lf 15906480325) (lf 15906480325)) (lf 111830139851395718072385586)) (node (node (lf 8043618172539877081226) (lf 900827139132686376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564839) (lf 806222408020246540) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 107761669537806) (lf 118211661586583) (lf 118211661586583)) (lf 2072701))) (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (node (lf 15101075617) (lf 1144030866671910996) (lf 15101075617) (lf 15101075617)) (node (lf 12953575611) (lf 1071953475719815216) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 7231970443788607258660) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1216014783430647814) (lf 3424615) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524425) (lf 9371729701549977747484) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 7674539163777948139528) (lf 1646665) (lf 1646665)) (lf 110620845065368920025317422)) (node (node (lf 7822230218758660702340) (lf 783712106397941788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333678120) (lf 8412580087702768582708) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16040714439) (lf 6936768482219049484300) (lf 16040714439) (lf 16040714439)) (lf 2007157)) (node (node (lf 103914386186389) (lf 954870335063883822) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639529) (lf 16577036300) (lf 8120639529) (lf 8120639529)) (node (lf 123159665246360) (lf 7231916391796985692180) (lf 123159665246360) (lf 123159665246360)) (lf 8523735103))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 6778429477) (lf 1035953271707844708) (lf 6778429477) (lf 6778429477)) (node (lf 11806208975238511067168) (lf 936856486645727300) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175128745) (lf 103365904662576) (lf 16175128745) (lf 16175128745))) (node (node (lf 14027202703) (lf 3473779) (lf 14027202703) (lf 14027202703)) (node (lf 4094042149) (lf 8265105201110486532124) (lf 4094042149) (lf 4094042149)) (node (lf 13490512009) (lf 7231916385199915925512) (lf 13490512009) (lf 13490512009)) (lf 62129856716849)) (node (node (lf 31338296188949) (lf 1035935127148740636) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 1080980466855444564) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8781532961585907662860) (lf 1728595) (lf 1728595)) (lf 16443416757)) (node (node (lf 2214846487) (lf 1008913530995081268) (lf 2214846487) (lf 2214846487)) (node (lf 9224227824150620029082) (lf 806234503185203220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620383) (lf 6936714446720102334490) (lf 8523620383) (lf 8523620383)) (lf 139654890127584))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 1144046259834699888) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 13959299123) (lf 1597507) (lf 1597507)) (node (lf 7449960547) (lf 8707746011679214305340) (lf 7449960547) (lf 7449960547))) (node (node (lf 936845490254872712) (lf 3441021) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 61027123601455) (lf 9372080982320913285148) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794253) (lf 129751499767816) (lf 1794253) (lf 1794253)) (lf 1974509)) (node (node (lf 12416393365) (lf 954870333990141982) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 806229004821676040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531287650685190164) (lf 6936696425724523053070) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 8389615707)) (node (node (lf 855771900802154638) (lf 1080971125435793466) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362575901) (lf 806234503990509600) (lf 4362575901) (lf 4362575901)) (node (lf 7181475939) (lf 6493992592248802672672) (lf 7181475939) (lf 7181475939)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 10805829785) (lf 1035937878545055816) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913244) (lf 1062939679261089828) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 125909316706469) (lf 108862389141536) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13490266249) (lf 3162463) (lf 13490266249) (lf 13490266249)) (node (lf 92919941079177) (lf 7895963154052764991516) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416012) (lf 8781587036667273412678) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 83418980732527781374738436) (lf 1008913529116033048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176664227982) (lf 8855392010868080934952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 663631) (lf 6936696424625011425292) (lf 663631) (lf 663631)) (lf 2007251)) (node (node (lf 33537319477275) (lf 1026913083346157608) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 806241099718197260) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 8707754993589701623822) (lf 14430150809) (lf 14430150809)) (lf 1711436586065690684))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 1035945575126450262) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 1112496872717058108) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012120989734) (lf 8781496945983028166692) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11745353871) (lf 3195245) (lf 11745353871) (lf 11745353871)) (node (lf 876603) (lf 8412553052910864777244) (lf 876603) (lf 876603)) (node (lf 44535120437257) (lf 6936696422425988169736) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031)) (node (node (lf 1677910035) (lf 878304192388087836) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607919) (lf 9298113878533520130106) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (lf 8121131061)) (node (node (lf 103914654638221) (lf 1026927929101942830) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 806232303759261710) (lf 12416622745) (lf 12416622745)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707)) (lf 17114718399))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 125357412778084) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 16577495108) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369576617) (lf 107763951239216) (lf 15369576617) (lf 15369576617))) (node (node (lf 11879587981) (lf 3375481) (lf 11879587981) (lf 11879587981)) (node (lf 7315365937) (lf 1008892086491807772) (lf 7315365937) (lf 7315365937)) (node (lf 1646789) (lf 7231970428395444469768) (lf 1646789) (lf 1646789)) (lf 1657386792661942320)) (node (node (lf 10330428900450345598996) (lf 107212853674012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 8855464099248444571744) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 114358605185036) (lf 14430150867) (lf 14430150867)) (lf 974951)) (node (node (lf 2080595983) (lf 1080971125033140276) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026805) (lf 936847138716516372) (lf 35738222026805) (lf 35738222026805)) (node (lf 8523538463) (lf 7231916395095520575514) (lf 8523538463) (lf 8523538463)) (lf 138554573062336))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515811) (lf 810731503863889944) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 1112519963803762768) (lf 811075) (lf 811075)) (node (lf 16040960235) (lf 114361826410556) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 8265042151815214858270) (lf 7449600047) (lf 7449600047)) (node (lf 1794255) (lf 6493893502061884063756) (lf 1794255) (lf 1794255)) (lf 16175177905)) (node (node (lf 6789122479188201341064) (lf 1026927928028200990) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466967) (lf 882803942382665736) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 6936714440123032567822) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 35736342749213) (lf 1144021520219095098) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107765) (lf 10737836064) (lf 8389107765) (lf 8389107765)) (node (lf 8634112179769926238370) (lf 90170691190816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293453))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 1026926277485690944) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 846775147242684452) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 8707655924293503942688) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740205143286557491204) (lf 3178833) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1384489) (lf 7379409283991684235292) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 15973376110) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 9298239963929923944478) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 6051198665889813790732) (lf 1925339) (lf 1925339)) (lf 16174948529)) (node (node (lf 10404369013426501156891) (lf 1135014319085289502) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 1112503466297262088) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 8707655914397899292686) (lf 1761367) (lf 1761367)) (lf 16980598971))) (node (node (node (lf 1335435) (lf 3211553) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 1008922877850550356) (lf 10805813401) (lf 10805813401)) (node (lf 4362592287) (lf 891811144321777712) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 129753110380576) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269899) (lf 3375461) (lf 1269899) (lf 1269899)) (node (lf 97318121808009) (lf 9297915703657241051164) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 78074452492296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 130855843250256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525703317) (lf 107212585238552) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 1144006672785539112) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 6493992581253686394892) (lf 5302181903) (lf 5302181903)) (lf 2056419)) (node (node (lf 33537319477269) (lf 107213658980392) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639465) (lf 1112496869495832588) (lf 3825639465) (lf 3825639465)) (node (lf 15101239449) (lf 6051252713483388846100) (lf 15101239449) (lf 15101239449)) (lf 16980549869))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 1017911383462019235) (lf 1026943869671735392) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879440525) (lf 3342703) (lf 11879440525) (lf 11879440525)) (node (lf 892977) (lf 900805695434719260) (lf 892977) (lf 892977)) (node (lf 13490512069) (lf 8707583853505326350344) (lf 13490512069) (lf 13490512069)) (lf 8855513644349823500462)) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880040) (lf 9298239979323086733370) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513271053890756686) (lf 103363488743436) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852564533)) (node (node (lf 846764701413228684) (lf 1135014320159031342) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1531963) (lf 9529876494) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8707800032884510294036) (lf 16846119067) (lf 16846119067)) (lf 17114734817))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682161262724) (lf 1080990367493259366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557105825) (lf 1112503470458011718) (lf 106115557105825) (lf 106115557105825)) (node (lf 126459139653800) (lf 114361021104176) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 14027202697) (lf 3506553) (lf 14027202697) (lf 14027202697)) (node (lf 7315365901) (lf 9371972895929856196636) (lf 7315365901) (lf 7315365901)) (node (lf 14027399305) (lf 107761266884616) (lf 14027399305) (lf 14027399305)) (lf 132507192107185)) (node (node (lf 10268893333) (lf 878294296917508126) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 9372081028500401651824) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 6051198666989325418510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 206716307161204)) (node (node (lf 105014166282395) (lf 900827140340645946) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 1071955127537877012) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 8707745992987516633114) (lf 1843297) (lf 1843297)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 107215269593152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 891811143516471332) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134568224772871192612) (lf 8707709967489032486944) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10268778631) (lf 3293521) (lf 10268778631) (lf 10268778631)) (node (lf 31339370061833) (lf 8412426952121298173980) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 5903588682303826657288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533805) (lf 8707800059272789360708) (lf 8389533805) (lf 8389533805))) (node (node (lf 46730922074131) (lf 878300893584719896) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403384938639) (lf 7379508369780556333096) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432133) (lf 8707529812508821061644) (lf 14027432133) (lf 14027432133)) (lf 1007715)) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564851) (lf 16577003528) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 8707709957593427836942) (lf 14430134471) (lf 14430134471)) (lf 16846250171))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 12953329817) (lf 1080980471888609364) (lf 12953329817) (lf 12953329817)) (node (lf 4228243487) (lf 11812134960) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 7674638258362913259556) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918820095354028164) (lf 3506533) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11342749833) (lf 8412499009715336232988) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 81372987424776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438324271)) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 1135002771931463726) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 7674584201973245181964) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 88521223397517) (lf 878304193596047406) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543129) (lf 9395658764) (lf 4362543129) (lf 4362543129)) (node (lf 1008923978503880856) (lf 7674584206371291693076) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1139548161054703804))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 3557105701) (lf 123158389522528) (lf 3557105701) (lf 3557105701)) (node (lf 11806208975238779568176) (lf 1071960077420576828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175128805) (lf 129753378816036) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026924169) (lf 3482023) (lf 14026924169) (lf 14026924169)) (node (lf 499725) (lf 954848890963263516) (lf 499725) (lf 499725)) (node (lf 114912455614601) (lf 7674584199774221926408) (lf 114912455614601) (lf 114912455614601)) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 1026906486276390940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 9372080998813587701818) (lf 417827) (lf 417827)) (node (lf 16174948553) (lf 7674728317161321299980) (lf 16174948553) (lf 16174948553)) (lf 16980549813)) (node (node (lf 18144022454287) (lf 900827139937992756) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 1071955127135223822) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510305311) (lf 7231844337501482516506) (lf 6510305311) (lf 6510305311)) (lf 16980517057))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 131950724448368) (lf 6912548903) (lf 6912548903)) (node (lf 12953526433) (lf 1062958370958917683) (lf 12953526433) (lf 12953526433)) (node (lf 7449976939) (lf 8781713125362212110384) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489046913160) (lf 3375485) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 7449485359) (lf 9298239962830412316700) (lf 7449485359) (lf 7449485359)) (node (lf 1486246157188972610) (lf 8781541966586139164680) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16175194321)) (node (node (lf 10805780629) (lf 878304192522305566) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 1112466082901360648) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650685304900) (lf 84671925010446) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2056315)) (node (node (lf 720663361889681550) (lf 1026922978950807610) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362575925) (lf 891811142845382682) (lf 4362575925) (lf 4362575925)) (node (lf 15101206689) (lf 8707800036183045177370) (lf 15101206689) (lf 15101206689)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 963880284506996808) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 864795044787683484) (lf 12013830180) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15369789637) (lf 107762877497376) (lf 15369789637) (lf 15369789637))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 6420223628153316507676) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 7231754255613330292744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368016167116) (lf 8781713136357328388164) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071953480082833550) (lf 837761897721184296) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758931085) (lf 8707556834106585333772) (lf 13758931085) (lf 13758931085)) (lf 2023669)) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 806229005090111500) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 8707745986390446866446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756268))) (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 1008923977362178134) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 1071955129416925232) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 7305757420083579682852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1216014783430770703) (lf 3457383) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 6789194545579406164104) (lf 7379508363183486566428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 84671522357256) (lf 44535120453701) (lf 44535120453701)) (lf 110621361578709332567638062)) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 8855446060660679245876) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 7231916387398939181068) (lf 13893165199) (lf 13893165199)) (lf 8389599349)) (node (node (lf 103914386186381) (lf 963877534318641198) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 1062947927746248716) (lf 8120639513) (lf 8120639513)) (node (lf 123159531028632) (lf 7674638249566820237332) (lf 123159531028632) (lf 123159531028632)) (lf 14093884496544902529086))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063587) (lf 1080989264223535204) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208974138999439392) (lf 1112503470323793988) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15503794345) (lf 8707709976285125509168) (lf 15503794345) (lf 15503794345))) (node (node (lf 10805682313) (lf 3506547) (lf 10805682313) (lf 10805682313)) (node (lf 3288637453) (lf 963856090218020892) (lf 3288637453) (lf 3288637453)) (node (lf 14027399365) (lf 7674638242969750470664) (lf 14027399365) (lf 14027399365)) (lf 62129722499121)) (node (node (lf 31337759285257) (lf 1080949681804935196) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466531) (lf 1135023662652391508) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (lf 1135041811574325428)) (node (node (lf 2214846479) (lf 1026919680415924276) (lf 2214846479) (lf 2214846479)) (node (lf 1126003273486450842) (lf 1112479277846396948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523571287) (lf 7305649328194964455450) (lf 8523571287) (lf 8523571287)) (lf 139654890127552))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (node (lf 11342766215) (lf 138551552344184) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 13960110160) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 8781532987974186729532) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 756691606870229022) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925325) (lf 130851011411976) (lf 1925325) (lf 1925325)) (lf 16175177937)) (node (node (lf 10805780617) (lf 963877533244899358) (lf 10805780617) (lf 10805780617)) (node (lf 9002839869819446395028) (lf 806234502379896840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 7231844330904412749838) (lf 14295916741) (lf 14295916741)) (lf 8389615675)) (node (node (lf 855771350710796430) (lf 107214866939962) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 1112479278651703328) (lf 8389140541) (lf 8389140541)) (node (lf 15504023779) (lf 6936714450018637217824) (lf 15504023779) (lf 15504023779)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 1080973874818842696) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671898681500) (lf 1062947929356861476) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16443613413) (lf 8707755003485306273824) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3211615) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766245) (lf 8264898035527627112476) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 8707493781512778776584) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598604) (lf 129755660517446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371656237074) (lf 1026904287253135384) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 954855488033030184) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 7231844329804901122060) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 15944730714125) (lf 1026927928699289640) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 792710508217499660) (lf 2023575) (lf 2023575)) (node (lf 15101255881) (lf 114358739402766) (lf 15101255881) (lf 15101255881)) (lf 1711436585663037500))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 811043) (lf 1080981571400237142) (lf 811043) (lf 811043)) (node (lf 12819325087) (lf 891816092325429308) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 7674728330355460833316) (lf 16040911075) (lf 16040911075))) (node (node (lf 13892837519) (lf 3162479) (lf 13892837519) (lf 13892837519)) (node (lf 1342130966965370914) (lf 8855274910680699322396) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1477224663142154308) (lf 7231844327605877866504) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 140203907735727)) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 16174686383) (lf 9371900854828492554298) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 8707655913298387664908) (lf 62128917192777) (lf 62128917192777)) (lf 8389566565)) (node (node (lf 103914386137229) (lf 1035935128356700206) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 806234502782550030) (lf 12953526441) (lf 12953526441)) (node (lf 745499) (lf 107762072190996) (lf 745499) (lf 745499)) (lf 1148555360443678910))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 810740302977712260) (lf 1135032459752079460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953575601) (lf 1062957276212330564) (lf 12953575601) (lf 12953575601)) (node (lf 16174882985) (lf 8707746005082144538672) (lf 16174882985) (lf 16174882985))) (node (node (lf 14027071629) (lf 3408249) (lf 14027071629) (lf 14027071629)) (node (lf 7315267597) (lf 9298167905236374257692) (lf 7315267597) (lf 7315267597)) (node (lf 13490495625) (lf 7305757404690416893960) (lf 13490495625) (lf 13490495625)) (lf 1657386792527724592)) (node (node (lf 10330428896601853558792) (lf 1134992877333479452) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593337380) (lf 1080987063925211232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698586323) (lf 8707800028486463782924) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 2080563215) (lf 107214464286772) (lf 2080563215) (lf 2080563215)) (node (lf 4362575931) (lf 12013699092) (lf 4362575931) (lf 4362575931)) (node (lf 12913288357932333449294) (lf 96767358402586) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 9371954879332323426328) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 15838576691) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 129754989428796) (lf 15906726115) (lf 15906726115))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 7449468943) (lf 954849990474891294) (lf 7449468943) (lf 7449468943)) (node (lf 1925327) (lf 7231763265011608305676) (lf 1925327) (lf 1925327)) (lf 132507057660081)) (node (node (lf 1269787) (lf 1035935127282958366) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 1112496869227397128) (lf 516135) (lf 516135)) (node (lf 14295802005) (lf 90169483231246) (lf 14295802005) (lf 14295802005)) (lf 8255266875)) (node (node (lf 53328528793629) (lf 900827140743299136) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810909) (lf 12013797408) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 8707601881097975398432) (lf 1876069) (lf 1876069)) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 1026927930309902400) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665309) (lf 1112492473059868708) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328208785445) (lf 8781442900588476366880) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9740205152082650513412) (lf 3211601) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 7822131141761518780444) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 16577839214) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722712165) (lf 8707755023276515573828) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 6493920523659648335884) (lf 1794187) (lf 1794187)) (lf 1007733)) (node (node (lf 102815008792731) (lf 1144021518340046878) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 9127223304) (lf 1515687) (lf 1515687)) (node (lf 5839151175) (lf 8781442890692871716878) (lf 5839151175) (lf 5839151175)) (lf 17114816747))) (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 106113677893785) (lf 1026937272601968724) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 936847140595564592) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 130852622024736) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 11879653541) (lf 9371702679952213475356) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044231) (lf 8781289765007005958152) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856897071) (lf 8781713142954398154832) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688745) (lf 9372080988917983051816) (lf 62125695688745) (lf 62125695688745)) (node (lf 909391) (lf 6936714439023520940044) (lf 909391) (lf 909391)) (lf 2056403)) (node (node (lf 33537319477261) (lf 1135014319756378152) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 891811141905858572) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 6936696429023057936404) (lf 14295834777) (lf 14295834777)) (lf 16980549821))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1062952873400696883) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 8707755005684329529380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026924173) (lf 3375473) (lf 14026924173) (lf 14026924173)) (node (lf 499749) (lf 9371846795140289593372) (lf 499749) (lf 499749)) (node (lf 110514274869385) (lf 8781370829800298774536) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762365821102)) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 8707709956493916209164) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 7852433461)) (node (node (lf 846763051944411276) (lf 1144021519413788718) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094124059) (lf 12013649934) (lf 4094124059) (lf 4094124059)) (node (lf 137453652033690) (lf 129752305074196) (lf 137453652033690) (lf 137453652033690)) (lf 17114734785))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613892) (lf 126456924405862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953559217) (lf 13288128563) (lf 12953559217) (lf 12953559217)) (node (lf 131956832010408) (lf 8707800048277673082928) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14027202721) (lf 3539321) (lf 14027202721) (lf 14027202721)) (node (lf 11068532865974057336844) (lf 1035913684256079900) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1646729) (lf 8707745983091911983112) (lf 1646729) (lf 1646729)) (lf 1974511)) (node (node (lf 10805780631) (lf 783713205909569566) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 1144052852273938552) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 6936642382528994508814) (lf 1744981) (lf 1744981)) (lf 1693419988264583224)) (node (node (lf 87421577519247) (lf 954870335869190202) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124061) (lf 1112519959777230868) (lf 4094124061) (lf 4094124061)) (node (lf 6510223393) (lf 108861986488346) (lf 6510223393) (lf 6510223393)) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 936847139790258212) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604253569890156580) (lf 8781496943784004911136) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 89462576903014139050622984) (lf 711654511084814364) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953940565910645915652) (lf 6051162634893771505672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501029) (lf 8781587035567761784900) (lf 8389501029) (lf 8389501029))) (node (node (lf 46731190509587) (lf 878304192119652376) (lf 46731190509587) (lf 46731190509587)) (node (lf 131404458745999) (lf 8855247895680004816936) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906513101) (lf 6493947545257412608012) (lf 15906513101) (lf 15906513101)) (lf 1007699)) (node (node (lf 8043618172539944263818) (lf 878304193193394216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466535) (lf 1062947927477813256) (lf 1466535) (lf 1466535)) (node (lf 14430134423) (lf 8781496933888400261134) (lf 14430134423) (lf 14430134423)) (lf 16846119099))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 116561319755860) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 16577331248) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 96768029491236) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 12416589993) (lf 783712105122873372) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 6936669400828223897608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 756690508633669660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583834161) (lf 9372080992216517935150) (lf 7583834161) (lf 7583834161)) (node (lf 16040730831) (lf 90169349013516) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 103914654638235) (lf 878307492130979886) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 12013633548) (lf 8120705081) (lf 8120705081)) (node (lf 123159665344664) (lf 90169885884436) (lf 123159665344664) (lf 123159665344664)) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 6778331173) (lf 1135030264486920288) (lf 6778331173) (lf 6778331173)) (node (lf 11806208975238779568160) (lf 891820490371940420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504023753) (lf 130852890460196) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879587983) (lf 3359091) (lf 11879587983) (lf 11879587983)) (node (lf 892989) (lf 9298113862040845713436) (lf 892989) (lf 892989)) (node (lf 1646791) (lf 90169080578056) (lf 1646791) (lf 1646791)) (lf 62129856946257)) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 8265042170506912530496) (lf 417811) (lf 417811)) (node (lf 16175079633) (lf 107761535320076) (lf 16175079633) (lf 16175079633)) (lf 16443547861)) (node (node (lf 2214846491) (lf 954870335466537012) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 806229005626982420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523620439) (lf 7674566195271317061658) (lf 8523620439) (lf 8523620439)) (lf 16980385985))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 131954482544752) (lf 6912598055) (lf 6912598055)) (node (lf 12953460897) (lf 1071965574978715718) (lf 12953460897) (lf 12953460897)) (node (lf 8255283307) (lf 7305793462074738245692) (lf 8255283307) (lf 8255283307))) (node (node (lf 936845490254889100) (lf 3391869) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 26941189316623) (lf 1134992876326813724) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 114358336749576) (lf 1695949) (lf 1695949)) (lf 16175194289)) (node (node (lf 101715094446217) (lf 878307491057238046) (lf 101715094446217) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 806222407751811080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531287650685304852) (lf 6051252710184853962766) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8523849851)) (node (node (lf 855771900802187414) (lf 1026927929907249210) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977629) (lf 12013748250) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843361) (lf 129752707727386) (lf 1843361) (lf 1843361)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 1008916280780783688) (lf 10805829789) (lf 10805829789)) (node (lf 1135012671898730676) (lf 11006828580) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15369789605) (lf 8707745996286051516448) (lf 15369789605) (lf 15369789605))) (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 10920724719606218145800) (lf 6862945485923151052828) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670170696942895236) (lf 7305541231908302716936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399416036) (lf 114362497499206) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46732801187861) (lf 963877532842246168) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410574) (lf 9297996775047603634216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906480269) (lf 6051252709085342334988) (lf 15906480269) (lf 15906480269)) (lf 2056437)) (node (node (lf 18143888236565) (lf 963877533915988008) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 806234502648332300) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 7674737325460087685134) (lf 15101255893) (lf 15101255893)) (lf 14020088513050675347516))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 1026938372113596502) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1112519961656279088) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 103365099356196) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9961593105864873598982) (lf 3506535) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 385059) (lf 7822257242551085383708) (lf 385059) (lf 385059)) (node (lf 40136939708425) (lf 8707556831907562078216) (lf 40136939708425) (lf 40136939708425)) (lf 110621361578709332299202606)) (node (node (lf 7822230220957885309060) (lf 878300893853155356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 9298059835337991585850) (lf 11879702697) (lf 11879702697)) (node (lf 16040714383) (lf 7305703363693911605260) (lf 16040714383) (lf 16040714383)) (lf 8121131109)) (node (node (lf 88521223348365) (lf 1008913530592428078) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 1071955127001006092) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 96766955749396) (lf 1794139) (lf 1794139)) (lf 17114816751))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1080989267981631588) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 13153894451) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175112393) (lf 7305793455477668479024) (lf 16175112393) (lf 16175112393))) (node (node (lf 11879424137) (lf 3539315) (lf 11879424137) (lf 11879424137)) (node (lf 7315267621) (lf 9371909845535072895004) (lf 7315267621) (lf 7315267621)) (node (lf 14027399365) (lf 96766150443016) (lf 14027399365) (lf 14027399365)) (lf 1657386792662171728)) (node (node (lf 31338296188937) (lf 1080971123422527516) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 1144030862041350228) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 8707754992490189996044) (lf 6107603027) (lf 6107603027)) (lf 991351)) (node (node (lf 4228128799) (lf 1026927929504596020) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998078618) (lf 846775146168942612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6107619359) (lf 7674584209669826576410) (lf 6107619359) (lf 6107619359)) (lf 139654889996480))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 139651063988344) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 16577593424) (lf 581699) (lf 581699)) (node (lf 909419) (lf 108864268189756) (lf 909419) (lf 909419))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 3154436111) (lf 9297915704756752678942) (lf 3154436111) (lf 3154436111)) (node (lf 1679499) (lf 8781713103371979554824) (lf 1679499) (lf 1679499)) (lf 16175177905)) (node (node (lf 12416458905) (lf 1008913529518686238) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 806241099449761800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 87970459942926) (lf 14295916693) (lf 14295916693)) (lf 8523833451)) (node (node (lf 1318945) (lf 1135009370007896122) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 846764694902824992) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 7305649331493499338784) (lf 15369789603) (lf 15369789603)) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 109964249989192) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 1062939679999754276) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 8781541979780278698016) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 8486258964412544385052) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848834) (lf 6936615357632695353352) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399366860) (lf 130855172161606) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 83418980840616371656237060) (lf 1026927927625547800) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 9298113868637915480104) (lf 3288719401) (lf 3288719401)) (node (lf 5436465167) (lf 7674566187574735667212) (lf 5436465167) (lf 5436465167)) (lf 2056439)) (node (node (lf 33537051025429) (lf 1035935127954047016) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 1112485874379390988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255833) (lf 129751902421006) (lf 15101255833) (lf 15101255833)) (lf 16980599021))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 117660831383638) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 15504007367) (lf 107763145932836) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600842271574514024582) (lf 3211631) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 401445) (lf 837755300651417628) (lf 401445) (lf 401445)) (node (lf 1477220814650114056) (lf 7305631303900850290696) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 140203773452463)) (node (node (lf 5838675991) (lf 900805696709787676) (lf 5838675991) (lf 5838675991)) (node (lf 12953460905) (lf 1035930176930496570) (lf 12953460905) (lf 12953460905)) (node (lf 12396716473473078771784) (lf 8781442889593360089100) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8389566549)) (node (node (lf 6936696433977169445004) (lf 1080959577409585198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526425) (lf 806241099852414990) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 8707745989688981749780) (lf 6107586587) (lf 6107586587)) (lf 17114833137))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682362613922) (lf 1135032463510175844) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953575585) (lf 1112518863486812228) (lf 12953575585) (lf 12953575585)) (node (lf 131956832239816) (lf 8781532981377116962864) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 14027202701) (lf 3424633) (lf 14027202701) (lf 14027202701)) (node (lf 4093943821) (lf 9371954881531346681884) (lf 4093943821) (lf 4093943821)) (node (lf 13490495625) (lf 103363220307976) (lf 13490495625) (lf 13490495625)) (lf 16175194349)) (node (node (lf 10330428900450345598984) (lf 1135014318951071772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93091568025198314593337364) (lf 9372081023002843512934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 129751768203276) (lf 14295916691) (lf 14295916691)) (lf 2089207)) (node (node (lf 4228112399) (lf 1135014320561684532) (lf 4228112399) (lf 4228112399)) (node (lf 35738222026781) (lf 9933086740) (lf 35738222026781) (lf 35738222026781)) (node (lf 12913153246644708950046) (lf 103364428267546) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503581351) (lf 6198817663272125448220) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 15839158380) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 130854501072956) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 9298113863140357341214) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695883) (lf 78074720927756) (lf 1695883) (lf 1695883)) (lf 1974481)) (node (node (lf 32437673631771) (lf 1080950779504255006) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 891811141637423112) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 7231916388498450808846) (lf 16443416725) (lf 16443416725)) (lf 17114833147)) (node (node (lf 35736342749209) (lf 954870336271843392) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389107741) (lf 10738393120) (lf 8389107741) (lf 8389107741)) (node (lf 59930162520133) (lf 7231916398394055458848) (lf 59930162520133) (lf 59930162520133)) (lf 3162383))))) (node (node (node (node (node (lf 548871) (lf 3326223) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 1035935129564659776) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021045) (lf 882803944261713956) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426180) (lf 7231970441589584003104) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9740205152083657170950) (lf 3244369) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 7895918118056491204636) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 5239505895649074839560) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930661) (lf 8781541999571487998020) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 878294296514854936) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 7822203205952626606120) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 7231790286609372577804) (lf 1925259) (lf 1925259)) (lf 958563)) (node (node (lf 102815008776339) (lf 783718703467708456) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 12013600776) (lf 1515671) (lf 1515671)) (node (lf 5839052823) (lf 7305757407988951777294) (lf 5839052823) (lf 5839052823)) (lf 17114816731))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 1026937276360065108) (lf 12953329821) (lf 12953329821)) (node (lf 4228341791) (lf 11811577904) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 7231916400593078714404) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 147336437276676) (lf 3424613) (lf 147336437276676) (lf 147336437276676)) (node (lf 101716168319113) (lf 6862972507520915324956) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 6051198663690790535176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826572574767) (lf 130857722298476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 8855274920576303972398) (lf 62126769446959) (lf 62126769446959)) (node (lf 647183) (lf 7231862344203410636812) (lf 647183) (lf 647183)) (lf 2056371)) (node (node (lf 33537050976269) (lf 1144021519011135528) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639541) (lf 1112497969007476748) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 87970862596116) (lf 15101141145) (lf 15101141145)) (lf 16980484285))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 2751766563) (lf 1035951072684589152) (lf 2751766563) (lf 2751766563)) (node (lf 35738222010401) (lf 1062952874139287612) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407143297191) (lf 114360215797796) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805698697) (lf 3441009) (lf 10805698697) (lf 10805698697)) (node (lf 303117) (lf 8265096193911231774748) (lf 303117) (lf 303117)) (node (lf 14027399367) (lf 6493992579054663139336) (lf 14027399367) (lf 14027399367)) (lf 9372026984762097385646)) (node (node (lf 14429708439) (lf 1008892087766876188) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 1135009369001230394) (lf 434227) (lf 434227)) (node (lf 15101206733) (lf 8781496932788888633356) (lf 15101206733) (lf 15101206733)) (lf 16980549861)) (node (node (lf 846764701413179532) (lf 878304193998700596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 94905178124558541550665754) (lf 9530433550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305367) (lf 130851816718356) (lf 6510305367) (lf 6510305367)) (lf 17114603713))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 1135033563021803622) (lf 1368103) (lf 1368103)) (node (lf 12953559201) (lf 13289021510) (lf 12953559201) (lf 12953559201)) (node (lf 131956697792680) (lf 129754184122416) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 792721504878035080) (lf 3187075) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1433647) (lf 9298194926834138529820) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 108860778528776) (lf 745551) (lf 745551)) (lf 16175194321)) (node (node (lf 10268893321) (lf 878297595452440606) (lf 10268893321) (lf 10268893321)) (node (lf 103915996881045) (lf 98417297514532) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 81373390077966) (lf 46734814781461) (lf 46734814781461)) (lf 1693419988264583224)) (node (node (lf 105014032031887) (lf 963877535123947578) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107771) (lf 806232304564568090) (lf 8389107771) (lf 8389107771)) (node (lf 193520556703776) (lf 8707755000186771390490) (lf 193520556703776) (lf 193520556703776)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 936838890433151012) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418382180388) (lf 7305793446681575456800) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 10920724719606218145828) (lf 9297870667660967264284) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172896167502018) (lf 6493884492663606050824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788193594314408036) (lf 129755526299716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 29139004497941) (lf 29139004497941)) (node (lf 855780697969049742) (lf 7822257249148155150376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432077) (lf 7674539165976971395084) (lf 14027432077) (lf 14027432077)) (lf 811091)) (node (node (lf 8043618171440365453450) (lf 878307491728326696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466519) (lf 1071955126732570632) (lf 1466519) (lf 1466519)) (node (lf 14430036119) (lf 7305793436785970806798) (lf 14430036119) (lf 14430036119)) (lf 9372081034554964132026))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 1135023667417153620) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1062947930162167856) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8707655926492527198244) (lf 1892455) (lf 1892455))) (node (node (lf 1216014782356905990) (lf 3408231) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11879653513) (lf 9297942725255005323292) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489704943750) (lf 7231817306008113594376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110621361578709332567834702)) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446953) (lf 7084387492795500675124) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 8707601870102859120652) (lf 14027448463) (lf 14027448463)) (lf 9224480056518695862450)) (node (node (lf 86322065875085) (lf 900827139535339566) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825541145) (lf 9396215820) (lf 3825541145) (lf 3825541145)) (node (lf 117661972889752) (lf 8707601874500905631764) (lf 117661972889752) (lf 117661972889752)) (lf 8523833455))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 1144037463741677664) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238779502624) (lf 1112497972765573188) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504023721) (lf 7231970450385677025328) (lf 15504023721) (lf 15504023721))) (node (node (lf 14027071631) (lf 3391859) (lf 14027071631) (lf 14027071631)) (node (lf 892941) (lf 9371900838335818137628) (lf 892941) (lf 892941)) (node (lf 13490512009) (lf 8707601867903835865096) (lf 13490512009) (lf 13490512009)) (lf 62129856946225)) (node (node (lf 18143619751945) (lf 1035913685531148316) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 8855446071655795523656) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 8707745985290935238668) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443547829)) (node (node (lf 18144022421519) (lf 963877534721294388) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004373065261234) (lf 806232304161914900) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510272543) (lf 87971265249306) (lf 6510272543) (lf 6510272543)) (lf 16175079617))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 1135039060579942512) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1112519963132674118) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 893035) (lf 107764756545596) (lf 893035) (lf 893035))) (node (node (lf 936845490254889096) (lf 3416479) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 34637904994319) (lf 1144000075715772444) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679555) (lf 8707800026287440527368) (lf 1679555) (lf 1679555)) (lf 132507191877809)) (node (node (lf 10268876937) (lf 900827138461597726) (lf 10268876937) (lf 10268876937)) (node (lf 9002857885867424759972) (lf 806225706286743560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 6493974567954688507918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389615723)) (node (node (lf 855771900802187406) (lf 1035935129162006586) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723839311925) (lf 16577151002) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 130852219371546) (lf 6913040483) (lf 6913040483)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 1026930679290298440) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135012671898730652) (lf 16577232932) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 130307497681061) (lf 8781532972581023940640) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 97318121824421) (lf 7822176177757792567324) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994218402152652) (lf 8707800060372300988486) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83417800140907063963435012) (lf 1008889885857701912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715618958) (lf 8486457129393218813992) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 6493974566855176880140) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 18143888236557) (lf 1008913530189774888) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 792710503654096908) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 108861181181966) (lf 14430150857) (lf 14430150857)) (lf 1711436586065756220))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 1026938375871692886) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 882808893070671932) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 8707709969688055742500) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10671480967) (lf 3539303) (lf 10671480967) (lf 10671480967)) (node (lf 483375) (lf 8264979100320919928860) (lf 483375) (lf 483375)) (node (lf 44535120453641) (lf 6493974564656153624584) (lf 44535120453641) (lf 44535120453641)) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 837755301926486044) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 954865383637680186) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (lf 8121131093)) (node (node (lf 103914654638229) (lf 1026916381881040942) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416622761) (lf 806225706689396750) (lf 12416622761) (lf 12416622761)) (node (lf 745555) (lf 103364025614356) (lf 745555) (lf 745555)) (lf 17114816703))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 125353654681700) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575613) (lf 13154803780) (lf 12953575613) (lf 12953575613)) (node (lf 16175112361) (lf 7674728336952530599984) (lf 16175112361) (lf 16175112361))) (node (node (lf 14026907785) (lf 3252619) (lf 14026907785) (lf 14026907785)) (node (lf 4094042125) (lf 8412724189696705167388) (lf 4094042125) (lf 4094042125)) (node (lf 114912455598217) (lf 8781442887394336833544) (lf 114912455598217) (lf 114912455598217)) (lf 1657386792662171696)) (node (node (lf 10330320810210796666888) (lf 85771236081692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482805) (lf 9372081013107238862932) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 8781541968785162420236) (lf 5704933395) (lf 5704933395)) (lf 1040503)) (node (node (lf 2080595991) (lf 1035935128759353396) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 891811142442729492) (lf 1548349) (lf 1548349)) (node (lf 8523571231) (lf 90170288537626) (lf 8523571231) (lf 8523571231)) (lf 139654084690112))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 11745419427) (lf 1144052856904466556) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 1062963873282097232) (lf 680003) (lf 680003)) (node (lf 1007723) (lf 8781541995173441486908) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 4228243471) (lf 9297942726354516951070) (lf 4228243471) (lf 4228243471)) (node (lf 1695939) (lf 6051171644292049518604) (lf 1695939) (lf 1695939)) (lf 16175177937)) (node (node (lf 12416393353) (lf 1026907585788018718) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 846775145363636232) (lf 516153) (lf 516153)) (node (lf 117112149942421) (lf 8707583856803861233678) (lf 117112149942421) (lf 117112149942421)) (lf 8523833435)) (node (node (lf 18144022470681) (lf 1135014320964337722) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094074909) (lf 846764698862321696) (lf 4094074909) (lf 4094074909)) (node (lf 15504007331) (lf 7674584212968361459744) (lf 15504007331) (lf 15504007331)) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 12953329823) (lf 1135017070347386952) (lf 12953329823) (lf 12953329823)) (node (lf 4362592315) (lf 1071955128611618852) (lf 4362592315) (lf 4362592315)) (node (lf 15906676901) (lf 114359947362336) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155211) (lf 3490145) (lf 1155211) (lf 1155211)) (node (lf 11342766217) (lf 8855193845887406506012) (lf 11342766217) (lf 11342766217)) (node (lf 98530627489893313900199942) (lf 7231763262812585050120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8781713137456840015942) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 1035935126880305176) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 9371900844932887904296) (lf 4362477615) (lf 4362477615)) (node (lf 647239) (lf 87970325725196) (lf 647239) (lf 647239)) (lf 2023651)) (node (node (lf 33537051025421) (lf 1080956278874701864) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 846775145632071692) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 130851414065166) (lf 14430052505) (lf 14430052505)) (lf 16980598973))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 1135024766928781398) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 8707745998485074772004) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722761) (lf 3285391) (lf 9597722761) (lf 9597722761)) (node (lf 499761) (lf 9297996768450533867548) (lf 499761) (lf 499761)) (node (lf 1477224663142137864) (lf 7674566185375712411656) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 9372026984762366017742)) (node (node (lf 10671562903) (lf 900827138327379996) (lf 10671562903) (lf 10671562903)) (node (lf 16174686377) (lf 9298194943326812946490) (lf 16174686377) (lf 16174686377)) (node (lf 1513262256791076936) (lf 7231970430594467725324) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566517)) (node (node (lf 720662262378037388) (lf 1080971124630487086) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416524441) (lf 846775145766289422) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 108861583835156) (lf 8255135771) (lf 8255135771)) (lf 17114833121))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 1026913085091496068) (lf 1144039659006836836) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557171361) (lf 1112519962998456388) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956832239784) (lf 108863462883376) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 11879587977) (lf 3449251) (lf 11879587977) (lf 11879587977)) (node (lf 7315365925) (lf 1026906485001322524) (lf 7315365925) (lf 7315365925)) (node (lf 1712329) (lf 8707709954294892953608) (lf 1712329) (lf 1712329)) (lf 16175194349)) (node (node (lf 10330428900450345582600) (lf 1144000076588236828) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93091568007182266614972436) (lf 1135039055815180400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 130851279847436) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 88521357615255) (lf 1144021519816441908) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 16577101844) (lf 68723839311931) (lf 68723839311931)) (node (lf 12913288357932333383710) (lf 7674728324857902694426) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515783) (lf 6641539521041959993372) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 15838666860) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 8781713131959281877052) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 61027123585039) (lf 9298194927933650157598) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794243) (lf 8707502790911056789516) (lf 1794243) (lf 1794243)) (lf 1974449)) (node (node (lf 10404224882845128286226) (lf 1080971123556745246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 1112497968739041288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134704470204565) (lf 7674638246268285353998) (lf 134704470204565) (lf 134704470204565)) (lf 16980599019)) (node (node (lf 53328528793625) (lf 963877535526600768) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 16577200160) (lf 106115557187765) (lf 106115557187765)) (node (lf 55531981545509) (lf 7674638256163890004000) (lf 55531981545509) (lf 55531981545509)) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p35789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2184425481b91d2206a7edce1f033237a27ecc3bb08dd3f5e47e8fd591ba1d8a7e9c6670cca17cc3244fd180920aac1324fcf88f6142c2484fcd9a863f2e70481971bb93f263f587f391d21fca7e3c47b00ae124a75fc3511d7d3f1610f87d687a30d4421d83d09f873f0c0d281991a213f0e68f819f1b9d3f061a883d09f7f189413048b191be22c27dec5590e5d233e46787109a1f01340d780fd0265202e09f843f03d102260cc8d0e810f23a44054001811200040434fbb872611ba7a9c6fd1ea5203646b880c912f237c44b4fb984e20c421e7c351079d3ede10588199032239c4104fb58dca1f42413c855104d3ece2848fb18d0219fc3974f9d81423e72224c449041d3ebe007801d04bd3a661da846e919b14642928e98912323344484d958a3236527d6c14d02593eae38b87230f553ea6495821f127536562938d949f4f1e0c1e74fa589021cba7d1c3bd08dd3e861b1813089cf139c7b84f9f85b20b5c6aa47fb90aa1fea45fc6e50f6a1b12412c8bf10493e7605e806901e13e6e23d851300a218942494f9989e613b431f8f978dd21b0a7cac03101093e4e096840b0261207e45f881e9f23012c04e47a58f3e1e943974f8f80de13142554f8d8af604b27c5c45d08d60e727c4c35506a600b27c3c63f098612aa7c2c7d90d761f5241cc89d10713d9e01e8f6682db0ac40b6809c9eeb00e40d080a692cb09ac31a495f8a2602aa4a7c0570929251e3b687570d4e1eca49bc34f02420ee41b849298bda1f62480c0830ffb1ff447387e89103220427548f990ca2212422c53f102f1fec42a888c8ecb027c7c28765102e34e40cf8e50902f028c6ed47659f0a0f344b2821f0456089c1188f7509ea027c27e80a112b62404494893702760d24213845d128e1f144ab87550e660ecc3b288d911c623e44508845102e0dfc0ae826700f60c3c07589310a9e09a4136892d0ca6253a4a3c929128e17444af4f8588ce2592702c0a11ead1fb646b87ec9b930ff41f389369adf0c3c13e86be92cb028404f80ed0bd23dd40508d6f0146372404f80ed03d607647c186eb0626381417d89649f07028404f8f8301d93d0e1dd809c91ef3d0c47b48b991d222e27bdc09f0142025c0734f759ef607d47ba86fd1f0713d404f84fd0142153c27080e69f0312e466a4f7f8556096a1e3c34902fa0f1a7bec349078d3dee2f48f749ef3215c7bbc8f911ed3dd60fa809f014203b27b9c5bb03b206027b8c0f503013dbe00181809edb1ffc432c8e910c93dae373854e9ed33b1c3f84f67814e121c7b2c7fb10aa21a27b1c86f11ae20027b0cecb015d20f646f883c9ebf044c1ae484d91f221323b4c7550ed13d7621f830e9eb7028c2038ee89eaf10cc7ab4f598c221cba0f7c1ef06b93c6e78d835c9eaf09c4199830e9eab13f427a8f5389be153a7a8c2c71c913c961a387390eaa0e9c7924f4f804200447a6c16b02553d2e22086bb04e20c6279dc4410d853b3e147837f1d9e20a278ec74b06e53c1e78e8f06908710f479d47e58fca210a1aec34706b93d1e47788909e3b041c78e80a3013e3d1a7a4cf3102b53d1e0d081951a213d161a7840d076a1d2c1b847e38eaa205c3f188e30ecd3d0e47c88d89e830ec4796c7551e593cfe7958294905f232c4174f3d814602840f54f3b81460d443c483d49e73216c46ec8df11b93cde1f58f269e6b1d2c7944f3382ba3cc678188e286eb0d3c1ba4f2f8d760c4a1e6c0a306a20f32796c2950ece3cae41788cb11c13ca61a783b506e13c9e1d88755068e1ce41258f258ece0d6c0f7c83b11b507ae0f5839303dd3c8e2a987e3112615b2790c20d1e3f1fcc474882290bf1f9442f4f078146027c7838da09e3b028c04f8d1f1b4e066c6e74f139e260572409c8df10250f3621883cc9167232c4594f1b9e320562466c8ef10211f9e3f388cd0e213c66408883b91de20ea78bc7e7108a0dfa78ac85b105b237c41648ad91f222b2789c81311be216a464c8cb11913c46393839c9deb1df439740198032004477a4f0f8e9e0dca786c4e51e1705cc04e4f0989662df2783cd091e0b065c6d34f038fc6205a780c3510eba1e243974eff849a092c4e943158eb217bc18a436f869e0dba1b9c34f06e53bf60b7809c9df3027c77c8efb858e0b2469d4ef9813e3bde71782cf1a453bd6272809c9de7028404f80eb02e603b2778c24d051d3bbe45688f91051225647c8894992f325c64984b319290c5624d863686270c4c1c883149ddb08f4140480f917e203a775c351079e1c741ce436d869e0db2774c3510f060f4a584c3ad074e2c22773c35107993b963a487aa9dc71144770c37f1d9e215a76fc46908b60e72433c8d710cd3ae60288eb8895711f42554edd88e6180c2444edb88e6180c02184889db310fc1ce483591d220d276bc2f301613b5637986969da7010c14384b51da30184042486b91ce21aa767c8f910893b3603380b09d971fc4764c8e70ff93b1e47388189d8b206c47487fe9d871cf43cb489f9142227a760c75f04ea0e7275fc43d0f120f4275ec7410d123aba75dc53501793ae628984929d6f108c10084509d6b1d7435e8eb384fa1922598c3a7075a2cc2758c593028216ca757c5ef0c113ab61d0834704a20fac1ad4eab855a0a741ce4ea987420f6422546358bde18d23b1c7550ec529e61d083ab14f1) (ReplayFast.packedGroup 6 0x40f623a80670396003481e50fd89a23ac268ec29f1a3943ee0bb8167073943e61dc8370a1ef121450250f581ea438a879c30b061a0e72878c675110143be284818f0f160f3a876c7eb0fe64042875c491092643a63099050a1cf095401650e58c4a253a871c1cd0b76060283cc1a120f242ca7d0c1711f4143861868f9ca1bf192432f50b98a2242e286ec05709e2170c2e0901b092d07960f381e48b7f063c0f388a08b7b16f42df856d10fb224c43e50db84d63bbc46950338a2240ca869d0d30139436602a851121af15ec24848199032083286ac05b216d434e15780ec8d931b1432586c8a1a305c40b1839ca19f431c0534ff388fa3fca866d0b72197083441288029dfb011c77e50c980ee0e72863c7f1218b3b2485bc527216d139e0e584e7015d430e0338523216d430603385230396065c765c0af1d96029a85fc2fb016542f60c790bb8876228285cc62920ad42de0e980aea16b016c0414f659eca029a859c14f01053ac62988eb0a163187475c50af8a2a42b602780aa9fe719e47f950ab901e1fda838c51120e142a629381d901653d967b28488a14f19f4852c67b0e5d428e095812d21431d441b7509f81ea066c7b9509d89420b9c31786c2a13717ec244509988f6144428450978cea21e284ac28301093e3602a8f8ca11b1444846500b8cf214c436e900aa1271cbc31e865c9183149c4605091847e18f42fc508f804e097a846c6291f8d422e37a90898c3e421e1528666826b12847b18ecc825f04d4009812ea10b1704397508383c2408a840c2a520ff014c12f8027025903ee07d907d8b2616b283dc439114141e67e480a6a0ef1fc483acec920c141ce3d1872ea0e318747fd506f8c3a136475c506d8986124a28fc51f094141ae02b8629092d41a62f690678fb21f5c3be87baa0cb085405e5063887a1e243dd4f598c363d6243dc609115221ea830c5292005417e27688b389f61a5a1bfc8b306fd417602a861d20b715ec24b505989b2124a82bc6790dc61a5a814c529205113ae40f84eaa0ab11cc03084b50fc221a424350538cf21b7434b5047a08e19f433d90518ae615e4397504f90d21fec053504d807a12d47ee904b849a1222824c6f50c3e1a5a819c04b0af640ca823c5110dea187434b5045809a04ca821c16b208317b42d9503f9d9202ba81ec7ff015d40ee3a68580a0731ca431650378c7e129a81ac7870e5d40ce26d8490a06301bc016502f8b3212a2816c66f10f13fde7fb8488a0571744359502980b63b5a803c23f200d409e2f685b0a04b233c45750238352404a810c53300e60b9c05e501f847a00b280ec5770e5d3ff60d48ffca0371864315872ea033076c42550178c5e19727fcc0531ff1405644e86b0a02703f40c550118062029a807c66f108d4036298900b8c7e1b0a804c05b015d05a60b081690739401e30a863b0bf1401602d88c0a007016c17d80b0a003016c0584fff8a6601cc05e4ffd81fa04b27f2c2ab01393f7e3c4843d079d3e9e1798ecc9f0f07647b98005015d3d4e33582f30d653c1626684aa9d6318fc2554ea980e621824b2cec911df0ba476648ed80b623a617480b091cf00c47f248df8ec23ac246bc5171fbd23562f48f52917f1a0445f416d808e05b2469c75912c9234615e8efa9197066c78246358eb218d231bc7590c6d18e63ac8638890f11cc243448b88e6122a246c4730919122623984888ecf1d543b345898eb616223d9c7570f65128e23a84a2893b11d424e44a188ea12821adc34706b50d7e1a3835e893f11d424f48a7883e3aa2450c3511f4d21862988f8690a72184429483390c220ca3eec8df0fb9215646f88a68fc321543f0480790aa201a43cc8e910f10036474800c912722844494877914221da454c8cb115120de465883690eb232c43a48cf91de233a45dc8ef11d9229647788a4909f23bc42747df91ae1f7a437c8d710dd211e47388468fb7239c3ed489991ce22ea43fc8e711311c4646a871090fb234c388487b91a21c42275c87d09d521e643d84ea909321fc275484790f213aa1bfc84906fd1f76423837e801b1f7400647e18fc200323efc7df00191f6e3ed800c9d9b148c7664ffb8096124a4afc09f12bd251e2168946929f11ec4a74b0987622c220c6c0a3031906260518188831f028c0c7419181460642257c47d095d129e23e84a69d77028475d40bd814202f253cc3ad14f10f561a883d487a70d441e947bb8eba1eea0c5c0a30315158e23f85628157027c055449188f61242082c35502090dc61a783709d671d7c75946498ebe1922756c7431d5912b623e84ac895311f425445f9890217e2247c47b091d125e23d8496892b11ec24a449388f6124a121c3530485164e3b085929d7311ec75c4ff9873a05a41b1812a9fef21943f54ff58dfe1f5a7f9c5310a1123060ec80ae913b22744604ff18c2618843974fef80ce11d43f587ff10da020c04280af0162127c09e842b04d23f927f4c06b1fd13fb62fd82831fd718bc3304fe980da0e727f3c66b0d653f967ca80831d9f0ebc7674eef9dde0a3a7f0c4b3007a3f842a047ef90aa1fba7f1c583029a16aa7f0c8850fe6029a7efc4b70a813f760308f949b9b137c2d8426585520e7212ec265002a09720f2c1e50739233628f88cc9a3b0ac41ce40899a3a06940444d1d9a3a067c6e6484b86fe)) (q (ReplayFast.packedGroup 6 0x12e42435025807a121a336c5ef0cda409431a521f80c2128290ec61f0d29486e2f485b2a433040c2b15217850e00027b4cf69014d48563d38694a427130c7e35173898642322b8c3a904210de61d2917282bf1cf42b8415782be0de40ab50c980ea4322908c5130921483e04a83bf02f148367c387f08427084c78f8f74892f014424b520b80b614748a8d1510105482646f85a8a40f018425a8082a40b148424f5203854a0972900c28f23ff3cac3b3518786be20ec8c351fd8aa615b28c3c8db230d47ee1258e3e908b211405351f980b6147480487fd23a947de452860ea3eb065c78a51f380e614cc25450378a6240da8f8c33d0ccd229645288daa3df12e429f51ed8e02199a8f5c51b0da215028f4c0530262009c13051e78a46465a8f2c51d0a7d478e0d380a6a3c31cdc3b351dfa036015c24b43f787e20fdc1f28b2ea3bb016c81f8084a3b718fc361830f23b301cc78251d7806e3fdc8ea51c1824e47028eac4b9006e020a8e9c51d0161474628e890180b6240405851cf9776016c5b951cd8dca199a822c34f06aa41128e5c8830a813e1e7638ec90a4e3e1a444c81f1111472636f9164a38f0ecc08987e29ecb00f47b251c5828a00b28e1c63b0d8547063a88372a37f1db48c18797117623ea76cc421064609a476c51bd8a3a02ca8ddc51d0a8146e63998794a2371ce488d51b78ee61e528dac8dd118d46ce27285b0a363145c2a051af8ebe1d7435f51ad80b602128d5c075095546a6029812aa34f067473c51a581ea46828d1cec91d9946867b990a8a33f3fa404e4f6b8a5a3daa8cec66b0a36211a8cdc6d30a853d8602d8f60a333019c2505103832a440a8cbc067093d205e40b8542a32b00c402d9001015e3e54041842b02760c7413488e6a327018424f519191f2121a78ac03d014d139e0a7819501ea04644048ec91d8e139a76cc3a91db11a7639a87628d2b1a54279869c84ef00b47c4827707393b6614a8f1508a1057609d81ff02b91e06393871d04fa3b623bfc77f0f0214228c7c219017207c28c6c42d0f65462e007801d04c54626259853ea30f1ce43b351858ef23df28c1c76d0f65460639e83ab07de3d7a3f1c7370fc605628bfc425089945f6211844ca2f7142c7fd5179882224da8bbc73722b945d63a58936a2e7044c0ac43d1830a0f428b8c42322df0eb43b3916d9e7211328b5c5ed0b5945a636988d6a2cf14742a091410161459633c8698a2b71bcc8acc50d0a9d40560ec85bb202a02ba8a3c6e30a6a1b0a89ed13511ad205673c9147102a3372885c4430f75436e2b190a49dbb019c0574815902a146473a84b11dba45947288061006e436c431886910ce3b243f78887010614fc0ff90090186362286dc03708e6122424385fb0e82018461e8c411cf6414c73e915b216636dc02680ab018606bc89e8ddd0ffe200484b886f0b7a18c42504edd896245948ac8e510186362401b84890bfa3b7403090db221638d403080372166121c2448741009e02ac6db8c3d188216f40d78ddca2cb394406c8e08a2b3219c8ac50db806e1224239866f1dba21e486d88850d9a235a8a6c00d047708dc11cc23b047220aa887d14d04bd436e03087eb10da020c04284a1075e436a40ac8150a32350c8878e50a2bf1fb47d6510fa21e39d241fc82f107d443e25881f5006e018483c8db720aa0b3c3f988651cf6029c24486f503263f2c2fd80a301fa1a5c27d85010a0643bc840d10f202520ae147882b0c1141564429152902b394428c8e75096241546a18107006e20543f98865014e12242438193058e17ec2b28e091c6a05ac84050559a8636dc1678061006e11cc70490550fe62194053848702220434041800d0fd20ad47648ecd019a362282acc41187a018401b87eb10da020c04284a102a6457c088810920aa033411b8fef1b11205601b8814a2c7140c34b481580c21fac4368083010a128424f813d075e05641358815105e0b1c14751618bf618bc141865ea2bf09ac23980a71ece1fd42b48867058e12241478eaf10572294415515d8ece3ce422550b3806642ca8adc7ed22b3221c8a951578afe40728aac1af2025454e2f2853ea2a344ec29f514f82ea05941ce503fa07e1fa28a6c2350019429634e86970efe42928a5cf4504b91f7e3ef87f4a2931874829514789b239ba8a2c5cf093d450e81f8882a283201c446513d9bba44f46c4513f908e220a81ec0f5207944f60e580aea2771fbc4465139858e36a289bc06120f300c483c513590de221a897c527225d3ece23e8fb2a267190c1ce51319d9202ca897c1d3016544b600d809ca2570e1c1c181f0a25319e43625015900e22027b6c0370a4612d48048f6d0911257e028895e909340544244fc18f063f0284bc521212d449e2f9872ea24b013428990d6a247019c29180aea243163c2544fad806e121c04185651f59447e1cb81f0a0e3137483850d789b2435a87fc57b21fd3ece2988fb2a23b0bcc05950bb831e42ec0c550fd80de43f276bc5291dad446e1d38766a2330bec7665117872e0c4288ac237001944468888118a22713347585111800a020a887c43b031d3dce3ff881b1ee5443645d87949dc33b84225510ba18a1fa2884c6b1220f2274402510584f2189412144e780b6139a881c03300b642cc3f587e910363b2427351018396402287fc4c10921) (q (ReplayFast.packedGroup 6 0xd341a392a1829e045a7fdc4c51ff545ee26b917aa15742ac08b529f80c2475294ec517096e487a94dc1ad0792078c0c450bf8a3a3b2485f5299a1f60272947c52b095122268cb888921e925964b28882a50312cc76d5279a05a221293bc2e7200149a608f802ca4cf01cc88951978a32454a8bad013087643ba7d2c47f1f4943d60ca90f4a1e313647cd50cd80c242ca835c2872489416e18d8814a03f42743f44fcd8a361b342a04fc789aa18947e34f838b2a129a7adc05520b53cf6028851109aa3bfe30e84929ca71444260848f8c3a123a702c51120d534c602584c50921297e431886910ce3b243f7888701620214192854094b712d48cb4a5788e643c2529c527015d290e02680aa8d8f074c86646c18d8e13ec3604a358a2a02aa512c0fd0311280e23e8077203d27ae3a1835c93a7066c6ae40238e76008a4dbc0a3013e26667e18fcc92ef1d4409390f8838b04840e2494b87e61a343ca491b8e6a215e1d8876680471a343b983e70f290046051899914b600441eb8ee913d60f6c1f083e51406274c4a5802324ca45d452b88fd144a246c46e884387664782405c3b10ed1008e051899914b600441eb8ee913d63cf42368a348023381450180230022297c4218a5283e7216c46e8768802300444cc8a5b00461e9c3cf8e051406028c3d681f313d63d6c20483d51dfe252c21d897703f24a042f6833f0fad07ce7028a03084a266452d80230f4e028c050880b0ef2215c4268f77230a1ecc34f82b7136e290c4bb843f24d607ca521c99914b617440be81cd1486252c2f69269250100460118e0514060044529c9eb2536202a011ce051406266452d80a31dd227ac20f929d0046297c3df87bd24f23e0c52b88e503ea0eb49474023a53a381450180a31332296c77489eb083e02843bc802314a634c493b92989a63008c5298e05065a280a011c0a31332296c77489eb0ef24a747028a03083e02846988023063e215c4db8f7706261a7c3d94d319332296c94e80a31dd227ac04f80a11a620b3c15b8e5324ce26da94ece0514060c6c94c929b90b6237493cca571df30eb43b44e059c0a11b479e4e059332296c3e08a5f1c0a27ac21487cd0f9628d447d884f230a3e0c10f822724f225da702c0a308063ba251ac99914b61f0452f87cb14a63cf4214877908ba1ecc6b786a7136d008e51a80231485202e20f8a3514864a6c011c0231c0a1132011c80b253900464cc8a5b0146008c0088f5b1dd21e0c1ea82630f4e10e477c929d863e26da94dc99914b6107c4538a35089e274c5218411040e252a94cc0a31332296c77489eb083e38142254f3d9332296c3e687c11e7a290c52f85d112ed266652b873313324a647eacfd511e126664cc884307ce27aa94cc99914ae1ccc42189eb250f1dcc3cb480b83ea0824100891b101625da939c8dd0ecd28d62f68e050bd2027c05092869333297c4cc8a03084a027c05083f3146a17a42f68e0524e64a1e225831b01d949ce42d88dd252a295a702c3ad14ad28d64cc87910fa926664cc8a35136d266652f876d01460284702843313324a1c19c8a5706260c3c39983b10d3e0e5c3b388d91eee1ecc2179272a50f10cc19b8d6f8a0e13f40508d6f062528d652f8791146a294c94383210ec94a1e23283cd250d28d605180a10f9e290c2e885cd12ee28d421a814703e53c4e09d83ab1e2645f294bc13d02b14a1e15b89eaa2bb1ce48ae4eff8636280c4218a5f084a274c1d0844b10b620f44cc8eff14ad4a069409286a52b1ccc3b3529384d20a3a948c73f06b94a3e42f844ca4ef215c7bb92770f6626dc34f83129dff0ec44e98eff251b1ce41ad528b876a4a263a5836ea50f027c011801104c63454011801104c649f2942c12103794a0e09f81e8a5030b1c04f927f85923482405c0a30142202a93ec2cf1bf549ee151825ea4f305f44a552778d4e1de48c64f619ec2404293ac8571eee1eca939c1f312ed49c63b3926f8f2e49b645d88daa49714a4925516f8e6645ba935c397063149a6051809f0822070a876c03100b643b40424eb1876e1d3c12b83728fbb1324758406380c601943ee52678dbe0c4a84ec523213949963a881291e51498e37c92618f4e1a6292fcedf0fa50716051809f038939c673882d71a9d49762ac8592a4b701cc016525986c20aa412d48e991d2472e76491caa00b149c80245458bca151292bc3bf0565491603084b7248949561cb82b2a48b491446b52358fe6221491a525387720db290bc14f242d176e039888b0bb6227427486aea497492c05852518a0200b229ed13f0a79073e03181cf015d40fe81f8082a49f353c1658e70a49b21c44039118a497201444e86b2a49314ac265806f0955491e28e805b0a82491689d8084a48712dc46b913b1fb9490615f8e5a83bf04040ef818aa47f0edc1b6523d86ce096a91dc0731d6148e60db84670835189e31386170e5d176e299888b1106227443f85df0bb607242c180bd095e0b9c31786b4a46f14642a152358a321502919c2fb23a1415628b9054a2c713c48b15231809612521afc3a706bd48be135922d8bde18da915c1d323b93e5e29a83091f2d48a628d86cd0a853f8e3fa87ed0fe221ac030852101063f8c24f4fc78a163f1a913c51b0a814896335867310f5488e30f851520a542760338ec910d642740585221806e) (ReplayFast.packedGroup 6 0x1f6a982c2a701e1476629991d8a5f70b0c6ae42f185e21ebc35952998e823abe7578635115a228a153c2a7185a0b0c64051178f561f4a7f2c4e50cc50a9e05f82a71ab13dc602484e51fc935861c991169a470b546fc4d2187de3c92153c0bf054d345e79587689a27219c24ec887232d0a9e24e82a711a32344697430d8d964ad2153c2ab093a34ec44c830d1ac247ac445889d110a219436882a71aaa145c03484e51a1a342c02084890bf6198c274c62f21c10c36024849d176601a4274830b061a0aac57c44e98a6a127469082a71aaa2ecc03488991d76072415593051a2e13a48cb88851036139468693071a163dc46894d178556012428b8bb300d211cc8cb888325ce344c0f38af8893b22641618d17093a348c301804311f134362728efc893b0a9c1618d350a2e345c44c849d0d9a34f46869196893b0b0c155806909ca3bf46828041054e34d428b889908e64b74442888b1106219444e886b091217ec686849d1a79343644182ab09ca2e642398535260e4c3468651338362063a24ec6630cd618bc24e86af0ba6467257cc4e52531061e97488828287050c0c34449839a1122153c0bf0a6601a444c82a71a7643f42688d610956146c36891eb0c5e176e445889d21c10a9e15388990586348c76d90fd26110a9e05f82a68a8b13440b6913309550a9e1538d3b21fa34f444c84730cd6146c68b86cd0a8a220c9738d0d0bca11f497d80490a6601a426882ab095212ac04e862f0c8605dc2ce85db03ca2be42eb919ca5fb10e418842a78586348429980691132133c25484ab0b0618bc28c85e5232e222c441889d10fe177468982a71ac21b44870c67525f90a9e2998069099e12ac32384a90b1e11f497d804921c202741538ec103ca4c5a810c1c920414c66013825a889306642245317861a3ffa44cc899262e4bd45bfcb7f170612d46314b7f897212cc5bf52f58a664bd298bc89918ea1d843af84b100d212b425980bf174d3dc60ca8f70a613219c44393091a7a345c988c6cd246d4c2643388870da648dc16a8d149133226463980a1097212cc9848b8d16ea2da45be847d00e63e2402782d516e54c2698480bf17494c2603480a108fa4bec7c4804517662e6416a8b949133226498493111d2a4c5625a8ceca62302fc9885313a1f616ca988d3091ab14c3e14f86410cc9099614d8264820304040c85309896612e444c930919cd4c3633792e6a61302fc984530ba5ce220a984c4b311324c246aa530780d20124983809ca6130b0c69a5307855601a4870830b260b190477650e182ee43ec0f290e091332264980d3011d4117760e685bb0bb94c0e2dd84eb21e94c061618e62a5ff03f40d7812c9f3b03f40d891a891333e7425c8cd5097214cc2588073095618bc91d92ff1986226467a52ffa47614cc03984ab0c5e33cc33586d3260233027cec0bf11a212c429980bf00e612ac321862f247611cc97f8d3d1a76348c68b86cd0a3619ac02482ab013a17940bb85431116220c44e92e90d623e7468652ff896214cc05f8073095618bc91d92ff1a42358444cc51b0da219d444c53018a3622661758898a5ff12c42998073095618bc91d80bf1a3e19bc3698519246e222c44e8d5f25fb0bac3584f9d85ce3e720c3c43b030e07b244cc6b1113248da7cec1e51f39451e33c9146a5f7028403480491f114be670f8de921ea3702465c8cb25f206846e752f991963682873c25921cd423e009908ea59b0d3c1a98262a12b016484a8fae9f974b7c0c78103214d3f0e0528fc31f952fa60d28e1e97ab071c96681c287ef0fdc5ea819b17d14bde27885030d314bd63af876100e612ba979ce09034e369a71cc2c7059638e2978c2c7183d387628d85171c394bbe3af84aea5db14848c952eb859633722dfc0fd0b7e404a47cc8f9232d4ba628c92e78b76211a972c14d05060002971c14f2166001408b521d8dea4872970c5bb039a060a96fc35506a2063a271c6f309c6199a96ec4b30a814b6e25991b0a5b31bc434b52d78bd2153a76ac50d1da94b5607e81b100a60d9c09950858b86421291bc5e5246d4b4e0b591a8902f179428c8816a5a3205c05352cf802e00ac12d52cd81fa0642965c74f06dd4b263b0814707394b1e20a818508354b163af865ea5871b143e08342a28f18fc8a348999132220a960c03d096623e48d852b186ce097280ac527202940f6291903ca2ef0eb48bb50eb89b243aa4a5c73b12953c4e0fe8f12a457149c91551d78972475a3f1c3b30fc545c639991709ea71b3c7a952a380664a8a52dc52314b5478e02091e2a51b1cd43b344e78066139a8a3c309228d463e21f918ea5170e9c94651998a4646621afc73906bd435e02a90d6a30b10a48c250ff80aa43fa932c40b24c94846206928aa383014490844978a26125a8bcc3b92381401e3a591788cff19fc8034c3da56230f430f82c7182130f661e92bf8dea485295ec8f90a814aee3ed87e9010923e647c8488a5730abc37a92b78c3e4ad62728666987b0b2c61e52b3827e07c2958c2c1184d4abe2198316a28b22148cb4edd9dba45148f252ad8d9e1ac2955c5eb01cd4aa60d481e3144a10c411947df869a0d2c01e87df1e293cee79d86bea4f7012493d480f901e1fdc7ba523d80a648f2953c4731ecd4a9628e8473069a0d2c02d84b9006e15043f0888ca547)))) (q (q (ReplayFast.packedGroup 6 0x41fe1638dfa9b17058416782af20fe362c66792338c3e3ebc9a3507f855e337c7fcd3c31cff187c9584cdf859e3672656cf65014e43b43f9824d2329310628e803d270631048f74c499eca311e2fd9214988b0b1c6664c4183f6081481f4c0fa2c617047ac4161981e02949e380e9054a39e401e8d8902c21bd490e8c41188a064c0d480a7241a32b2622c0530c3e097c11f935d258a4eb40b5907f0aea4f22620c2a51cf2058437a851d007a31146208193014e1fc4764900105ce089c1a14c41987a091473c803d276614744328c41232931160a6822b26d247420b0c51d00a60a949d68245059e00f46248c4719be31148ca87f310ca029c24481930bf64ecc12f908f029a058411e923323a23fe473f82e708b21ba41a153c98f3a1cba6f9c2c71be54f1e6078e36a5a70b1c6644e37858e38d26b6c2c71c6d333e1638d78981f303c1b382a500a6096c01380a501d206dc96948e7a16a14748f280af029a178c4734c0f999e303a60cc6f523ca178c23287a70fb130561638d6c981f00f424488652786306461e8c15058e332c607852723294f161638e46982b219428e82c71829306643282cf058e30620b4c16904653066724851d18314f0e1638d7a999f17ec95f8c1d859e4efa60ccc1d1832465466753c18dea417a9dfc2c71c9530566668c1523294ef68cc862f2777139433053b98bf64ad29dbd1e70b9e448a9dac4370d894ece24484870bf6159483f53b180de34329d3c303274d473627291cca75f06c480953ad869e0d4c12d53ab8ebe19929d4d23d003a4d1a9d3c30707394e9676686a523314e8e0d08caaa743069466e539f8bf64d3e26f934ea73b3aac33353998e024e629cdc1a11b594e6626f8666a6570d3c9955397807a4ac41b3923d0bf6009c24491a910d205343f790b4a72b13242a75393a01207fc8f250ab8342053c83c8f75000a42aa9c8c6ff270d3c7e1068f1f014d4e3e37f865ea71b17ec9c5c4cd27131bfc333538788ca0d0a9c2d2b12137219484d53838a3a221444188870fe63b243f69011201207dc85a5381827e05e288bc7130e3a1d7488b537f898e12aa9becc61096a2e02900c3b124014dee980889d11163f329bcc3910c914dde3168662a1f31d3c87c44eb8b7613ac84f537580de12b281fc05b207d4dce3ae86c0a6e3101c0c7536f804e005409951958fd61ffc8ca536d869e0d442094ffd8aca3ff29b5c75d0fad0bf6294805b0fe21fd476487ed015e02c417e8082a6cf221c7e653598dfe14c431f936723564d64755536985ce0d0a9b3c6ff26b54d961a187d70fb24d8e3be84410f754d868428190a32346442a0535fa6ae1d1c333535d8c461d2c12e535b8c7e19929acc3070f721b029abc6670cca17cc31648e7839208ca17ec13b08560bf447353558c7e197a9a9c07309514d463ab87590d5d4d3e37e86669f3b0d9c7ce534da5ea31a29a5c5250bb94d261ab825ca68f05bc7b8533f8bda1f5a201c43108062282408c15910223d1c2b64fdd896a3f72983d30701053e860298fa09e4717bc3a088ab8c123c8c4554f69832e3da499f5345890208fc01653438b2616ba339c6730b72211a9a0c5e323654cfe0cb90e2a67b0a0c8e6533b8e8e18b299cc76911ee1eca99bc36107814c0628d9300a5cb16cc9728666a66b18bc94e532b876a0e72153c2a726564cce1678e66a6634514053532f85564732996c5830b514cae16082a6a28b1fcc8a253298bf6199a992c52525cd4c360b59305836a04aa1b5c57d06d604c235dc6bb0d7a197a980c66b0d610a9e15380c122a948961648e2ca3d30b347285155a5f634e284ac16b036e0d9c0975045a3264a7c2c1814d22d53c162998f049f6f3b4c3f587e910ca21ac91091930aca160c8b546718ce248926f8c6031a59343e2198310854f0a9c98048238bae211a224c1990892208c40d9324913307347db90f48f630d9c91e8027235115c6141923c86c7020c042814d050647a2153c2a711324c1428c909526520d8c2b882c91be115c68cb888510ca3b6c7164363a12a380484a93292656013c66a803708e602848cb88851116220c443888d10ca22743f68827244212242b285fb1cd215c43d88db5261a03f40d78d0f1f5a41141b18061233a16d48aa818f03ce0f3c38e81e51406397a3d8c66b25ce376a2b8c66b0d9a00dc24485fd0c024884239814f0ace4cb48598c27185600040398533099a017402f85e50956467431785b90d5e1c443d885d70ae2212a995d32b212a4ca49338e010a321a7c9989197110a219476d932f1c514cc634f8245232e146472f932f806e22144328489110e1fb4441886b00c2487c94f80851ddf234c13581551ddd4cb60a7929f1cbd4cae84a8cd4a6534254733532783324c961e292e0a12b0b0c711909505864c82991c6e50cbd4c8615e8e4aa63b0a0c922509585864c5c98e9095232d4c7e3688ea6a12b425415f8e7aa12b00dc4428865091217ec44387ed212a4c7c44387ed111622740a78ea7253e146c3688e9b0a661334870862f09554c7698b9197006e091434f888310d6221c3f6888510ca12249108741263a499c74d531f910a21949108037091217ec2b2930d1b894c7628b8061243e02141428eaea63719dc2f285dd10fb154c43e91fca62f0b0c678530d809e06ec1b393098266009c13153078216) (ReplayFast.packedGroup 6 0x91e1b38246983333040cb8cb2848f014c12349019cf6067c6f648e7859635b2150c25d211e4dc214bc2a1052e0e72434c2cb1c15132e73d81a51c45091e24484870bf615949844239a11e3eb20b0c06f09964a3a086c10d01c6043411c816110d2091c47382af0dea30640d0890098330abc37a92b72751239e6e088e70c3e4afc7f548e791ce00f495f85fb0912219c4438c1897bb0b2c6f94869821a0abc11c86f502c2037c4348d67195a2402434c6f501be359c6ba81a118911f7e28b9188848f037c086c10d04721f7c5ee824710d2187c62248698a1a1bd45c592eb058e458c34a90570d2e1ea46668cf3054a097429482fb01ca10442038cc11f963dd465987f1039644c2123c239059e00f4239831b00b641e46b88d630bf6187c24488690fde46b485a81090fc2091c0728df89ac7016c83c80e527523276152939897bb058465587df047204340b08bdd0bf6187c7b280e5058e4e6c6d14bdd8472143437a81610d2a415c1638bdd11ce0a949ae8d6297bb1bd4286869720ae1a548b1803d0f5203946d682a504ba4b1420884071f96232c05387f11d9241846e348e7859644e23efc239021a058465188e70bf6187c7b287df034203946ba48e7807a239c1638d7b054a09740728357215635d2473c6f5059648546b2410d821a337c086823917ba327437a82cf063633b46b88193033637a473b93c4821b2f7411c8c9d014a239c074823902c24bac167831b021a35c40d382c71c6a0a9430f914b243935c601e84731c19358e152825d1e8a31041b848e797ba08e464e80a501d21bd4231810d058e3334152861f243a0974847834322c6104420382e7031e32cc0cd91a4821b1bd401e847300b63fe40c988e7021932b60d081a71ae1327664e82cb1b11327637a8c490dea064c0cd8d6b058e39dc6bd4c4186862fd61c28c9c97bb358c11c816117ea370461e8cab0a3a2f746d38c4119592fd65fa8dc09cef0a9473b4cad807a32b25facfeb1956118c37a803d1ff2064c4738bf49ff31474876901105061fc41a18ec924ed3fae1658db69cef187c90e8e3984ba423c8b193709ac705846b347df858e358a11cc23901c61f7a109c1a1042538de9dc84888fbf0b3c3ef8ea099bf0b2c73c47df82c21f7c15a82cf1c462f868a28f74861b17ec1864901a7723d923efc0df04730b3c67881610472337c02d82cf056a41e471142b5859e3712086c4870222043485a82b523a108e6072816119be0b3c6788ea100b60b3c01e8473063614744808f651ece029c87687df04721fcc1268be123292406167890108c637140d38e7a9203064c28e803d08e6016c473848712023712706cf651ece08e605387f50fda1fc43a0805b21da42d4983824d02a608e2480c111021a42d448082b58fd60ad400648e780b6218c43488671d921fbc44388e69b1b219408884869b1714ac9ca4d878a1a333e29588d49973137c90d4c9d87060c62623c5fb257d305634a87a921492fd66238488978317ec7f54bbf855e4ec2448cec910d64eda0fdc89102b10586165816101c630540b0850d0df62fd40fd803d08e632e45df8f671eca029c2b285fb0fe2415c34a8ec910d62f0402982a5211e4eb49ae92c5217a160c8f38c9d099247b264eccdb20c239da5e0ce3920c24b4a5dfccb90a1a1bec01e8473193a2f045df8f671eca029c2b285fb0fe2415c34a869710d63634667867b0cfa0a94847935d0e5e42f42c192ed0b16361a65cc50d0df607d40c98e37054a187c90e9049211e4f048b192c526ba141c2808fc322ea3f2a60acbf5059e39ea5fbc527207d2fd65fa80e302c12fd60fd816117ea0a0c152829d055a2fdc60a8c450a1a1c0401e91ad21da1fac3f48193032e21947648489090e17ec2b2905722c61a543d493cd01fa4b7c8999013079207249649009217a14a46424c15854a4f0a5fbcd8b17eb2fd473f8ff9188a07ec0b0803d00b64e642fd8489218a218a5fac2cf19be307495885fb1eca064c9cb8cf085fb065c6f641fb82c2038c0fd82fd182a0a946f942fd83f60584167803d0636305465c8d711c162fd45fb850d20fe064c7b290ed014e17ec12682fd20ae383283fc161059e07ec705850d1ae22fdc5fa803d1be6091430f90571c1a14a417d8901232a053443293b2982b03940b041fb82c2038c0b081fb054a3052661c5fb1fed07ee0fd8e7f182b03949d441fb83f60b3c60a8193036e330c8768f65050617ec12692b11bf5305660a8d8b854a307260ac1fb059e0394661939720fd07ee16781fb1b160a9460a50bda2c6436a6c5ce7f182b039460a41fb81ca35da0b0c1611b1607ec9c14d138bf623e20fdc2cf007a07ec73c8e7b1a26064c9984d138dea00f499881f5007a3f0c68980fd091217ec8b18695217a404a0fdc2af008e11cc9e586f503f6064c7b38f650aca17ec34a841102de4f1c09841fb855e39fc0fd93c4a78f006c68641fb8dea312401e851d055e39fc37a8047032e4f349e7886310ce3b2444391e503f64f1c05753cf81fa122424385fb0aca458c34a818f080e04ca9e6c2c71bad4f2e15782cf27963d942fd92b1277d4f2e16781971bda0b1c725816f1f3939161638e44a70705849c193cb01be4ae46f953cb859e037c7055383855e4e0c06f8e7f27514f1e02c8d0ca7530b1c6fc5383855e4ea406f9369859e)) (q (ReplayFast.packedGroup 6 0x3f8e1678d5297a72f4c6dd8d4d1a07053c03985330d9a146c3358f7503421fe43fb87f3113a209444285410a8612c42f184ab0c5e4c0435782e70f5a3ffc0e4820b088a3fd25e9c6cd0a3612e401b82cf059215044428865091217ec7f18bd31a053f8e01b84b90d9a146c2a0888510ca221c3f6814f00020a0c9c684889a8b0b3c6ac4d078962452a649c1e5073a0c1405e4bdd8bf62f4e152938a90d3030c1b18bd31a0e21a468f8e231cfe4ea2434cd0706c62f4c24c869f1a8a2f7402982a5192621a26a2c3631a3d341e1b18bf3859e347a1b1c0c317a60d8c5f980c9188a0d8c6834bf3854a014c24c869f0192341c1678c9319e122ae30f867b04be08f486f436381862f4c1b18f5b115635141b18bd31fc62fcc60e4fe38af6136486c862527723f8c44287f320220b842654fe3806212dc2908fcd0a7e132c2f18fe320214ee671a82e31c9535161b18bd31eb62f4c1b18d4517e64e129d9c2c91a594e5e31290d89a8b43643128d2d05920b146a250d980aa15ec26c849486c72f4c1b190d91a9a4e5c73f9399858e38f29cbc3631a9a49de1658e6ea1b33f246a6505d832e37827e4c2cf1d1d35b625890d891572f4c1b188ab1ada49da7adc51120b935b66b682cb1cfe39e26b6cd4b188f18a42888f5a91570d8c5e988ab188e35b46ac4c479d122fce1528625256122ae73c82cb1ab10d8e06188ab17a63f241b18037096a311c47c436386c64e145f982cf1c954e1669682c91ab90d8e73f8363006e12d49c24363896a018482a886506c54e166ae8fcd054a4e144424fc991562f4c93b93971cff0a9473f436386ce00dc2448487048e17ec2b2819306c63f2478a53979ab20b3c75048ab818622aa8f6c2c51c9522ae45591ed1f862fcc1658e349f87350c1628d2c915719d401b84b517a6148423a88ab272e0b3c82a82cb0fe621e473d80a70b6a48740c985bf1f854e5e24c939700a61a7c1528c938c3e097c11f8c92a72f350c1668d5c9157091425a8bd3020e148423a8e791ab20b3c5f488aa9ecf0a949d648ab9ece3c547b287f10e8221ac90f92ed0c6222aa9cac2c91bf14dde36590a5806e42929b8c0c919994c2e1648daca4fb0b24666513780c2235c89d90b299c312dc65d4c93847a19249c74be18aca47025e9c0c317c235645f0917517a62f8470f928f1b812f4e5e98be10192324c9988ce09927324c5f08bd3226e1894744513789620a949c44c9397a60a945f08c9325a636e2649d1371c3e2f865f08c931a0f032464c4c9397c2324c683927d1a11341e68f8be1992603245e98d07195612cc5f0930a9a0f00f425982cf00c2341c83c90550fe6219480884890326065c2fd8dc5054a423c12e86f5243a458c7a283430172062c6d04d07859e388c30f8d069a17221444387f310ca1fb4808922102224a7a683c6f5242a0b2c7044c939a162f4c68380c92662324a95bc2a52705341e9b88d0b17a612dc9bb93311a9e4adc683538389b24e229bbc2a50c3e1bd412e92c5069e411c6a653719a16347a9b3c88711ad342e5e98d0b26ce03249988ce2a6cf12dc89b9367096e44dc15a5367854a187c37a825d258a0d3c8238dbaa6630a94969c6ff1c0d342e6859161859e388a703c62509b2199a6d5c62f2705342e5e982a50c3e1bd412e92c5069e411c90a82cb1c0d2f4e0648bd31a1645846d58df719964a3c6955161819212cc9698c8d1a0634540309160a5a703246fc8ccd251e36b2685d277272a0b1c5e992d301920b2464d80610966458468552d38192326437a8043214949f603084b322c3127485950a58966465c826c06109662214441888710ca21ac3f68489253a45840424bf389664154432904d093b1fb424e4bd3a5a6429472380c9199a12dc0308bd31a0634540a7803301061fb49b3937097a712dc5f9913717a62f4482382cf1b5d2fce5f98bf124fa411e823848ea14b4b4c852933126ee4e561638d1ea70713643305377806a0b1c16484b700c213649b890b3010a342c14186f50c3a199a9b8c4d90fd221ac94e862f1aba1bd430e865ca6630b1c6ac5329866a02f2855c1cd21ea16ec85550a5a5a645d4852930b81923302852d30b0192326485291b18c3a4afa852c03b01924e8c05387f3110a126434f81c7214a46c46558cdd0d960d6426c861d26522aca852c4b10a22126434f861d091e15cc2bc86f50cce197414e875f0c921cac852532986ea0db41db865f0e2e0e14324530b8192326406482e119e14c26288861d0dea123c2b98c14891f144426c848ea5a74b4c93b8d4d1c2612dc89b8dbaa5a7032467152b780c244dc6a586cd216644ec913528f896a44da93bc0c323d9486e1628e78a3db4f146ac51a581fa44ca8cac62f05061992004c009057545d60648ceca2971bfc994514587620a3a350c5bb039a065c2928f69014e002c3f887f310fe4ba444285df0d4248da89cc6752615205e40b8f74a2630b241678d26a1db00fc0d18359022d436e02493aca17b0b146a050ab9036226c2ef507f8a4a4c0a5cfc2c5173d3fe627286649fd7071c0c54fcb9b6e067c6d04f51858e306a788c197279939de0d081a51b6d39160cb8de89c1b04fc0f64e0b858e304a6f9c75f0e261c7c9bb4d71859e39126b6c2cf1ea135961278f249ac71c7478848e7859e239a656d3ab1fa531266ba81a51b11) (q (ReplayFast.packedGroup 6 0x245e28e8ec903a6027c891900917d612ec5b848b9975a22e404f81cb0a3a245c764910122462e1c63384bb808a12ea48bc7e9122e03545c3491780b6053c88184e723aa12c42b291c118ad22e606a8bdb170e072c28e90091d92220c8cb84b9224a315a44dc04f1ecd18a602d901482a7220c914409197f603dc0a98091175a2f1444d802f007a00ec62b86291825226e0cb920d014d02460a98c2917f603dc048847983a62f12048cbad08f2024444bcbed07160e3c1a883550df307c40c440919eea1fc476481070a6e0e341c5835306a20d540df81c70146225c0c884ff09e2226c18c8bc50a3a02bc02c802d0df24bdc2078343012203a244dc6e30f4e459244bc38b071e07c2439c7a7082911e64398bdb08f235b462b447989722e1c2598479177e2faa23cc4b3014611e46334873902e21cc5c38c5720662f6a314c353069e18a41314873821a2eb240bc53700f603a20a9c0f717f630a406a881710e62e1c44b80d5170e1a0c5e2805b02a642da44bc897146a226c5ed81af17d9226e44b8a35006e0d4c1a78bdb03762f1461f851d0396477414182c504b6304a44bc04d17b521ce40b80d509722e1a40bc817096242c462b481798ae035440b8b86904743144414817978a0354028809f08f63e2402c8515216e0e341c78051013e11ec7c4807900b220043f690b321fe2f6a0a9c037097211cc02d87ff100221943f69221091247548d685690216054c8a6477b86a60d3c7df468f897204322efc2a321b503de07b8bfa857303e45bc84b7189903e625c8f0881ef30a434780c307160e3c0f680c9014214dc1a9835517da03dc5b480f9102e208c23e8073005e00b207cc1970b7607342f2851901920c2429a8fff16fa11d43bd80f90d8a1eb42ef889b103621e415c92e081f319e407c477b8dc603e61678b8c81ef2eb4005c5bb039a179428c80310d423da40cb800b01f203dc80887f10fee1fcc763887f25ce209444292e10bba177c3bd820f232e107c3d984b7108b23f444b8588904717945c786a116d1205e0648b8f06c62df2406c3090a6a19e437186c28ff700e4422468f98521a3c3fd80c317591fee0648b870bca14641a8834f06aa00c429f8885111a1fcc4138f75014e2f6c0c981a5144a30fc0e4936d088a0844163814d2352304a347c0c9170e179428c80a10a6e1c9c1c58381071e12c425b84b918ce315c23e91f300e648ec7c487bb19060154028811902f22f6c5d68c7d029e3dd40d0848f0fe21fdc2ca88250cea29ec48b8823041912ee1a9835508fa40c223cc47d06a60d54023903087971cfc9434305854a187c90e841104b9079e30f8666830f065c6f241198976046418281870bca01cc29984c3095618bc9a9847d014201547c492f50d9a146c3359229110a222c45c889d26021abc17387ad1ffe051c321863d00aa1b3433590ff0af643642c584f109e617ec310864b0c9e1a3c39787910f1e0d0c0a1843b265607b40c28132830f0b3c0648c99060a0b3c9888d4d0d9a222c44e80731e0a18bc98082e71ffe2eb4442886508e612e401b84890bf6061c68881e70a6613349a9858f25ea3aac9c441878cd6061a182c8691d2a0c148ba436581fa0f2c89943059ab200c408c836508f2391405387f110fe14cc2608073095615ec02a849508fa02847c486430c9614cc9a9858f0b064bd434f8de91dbe0c142f1934a88f314cc2608073095615ec02a84950be611f405080fd220a00b21b2c031023219ac1b28e45014e1fec3f8436598e601cc29992f50d063c14266864326a6163c649817108f2165437f836488f301cc78286430a6613349a9858f0d3e1bfc23c47fb9bd23b1c3fd932486cb01cc29984ab0c8603f49a9858f25ea324c76f8fa1055a0f041b293568ff711cc00590e31bbd046608c84bb90d23f8a08cc4bb102e046225dc4bb059e342225dcbd30232340c0a780730a661b3428d866b098612ac31785e524521fec445888d032a227441393010d5e0b9c7ff81c90422111429984c326a6051c3d692f50d3e2eb468881e71d5612ea3fdc6cd2452222c4468827113a083481093008233032408c8cec8ff311943e941199b8204646ac47af8e9e1cba25dc6ff00e614cc26184ab0c7a190c9a9858f0b1612ec2ce8478823304644348e94823314945e981a11eea1fd440692a30fee20943f687f11d8e1fe444e8033029e19ac08c907900024444971800700be01743a283a3108e15540398533098612ac31784830cd61ebc9a886af0d6210b478b888f0ad51ebe0398533098612ac317866b0d3e1b2c3d7820d039202f417385d70d6d1ebe29984c326a6163c03984ab0c864bd4644411980e614cc5e984c3095618bc7ba87f7104a1fe444e81a1029e19ac08c86af0d621eb41738fff0392083410584450dfe178c3eb411997a606847ba87f5101a4a8c019814f023112ee1ce86670fa60f0431286210f4a0dd223cd2f51dbe0c1208cc48310d212ec08c8872860b419c3eb830508ef110c7ff41198a66130c9a9858f00e61b2c25586430c5e4bd47ba87f7104a1fd440687f11d8e1fe444e87fb034219ac34f8c89041a072405e82e70d6e1d5c2eb87af110211e400584770232045c3a288ce9913178c97c8c7319263b7c1c1906697a735145e988178192205c1678c88902f032464c86cd102d2f4e6a2886917a6) (ReplayFast.packedGroup 6 0x308e01e904f0919307e269857b1f9d0d962e18364981706847908f7497c700cc9834bd7854e03aa5e5c0cd10d12ef63ff886d110a4e948dd4bb78f4e47225dac03709112e96368851b0a852e460d990ac971f072c8914b8d83fa45f25bac35b107e0a4a5b8cb7105ae0b4c7184b719c9e0b747134b6d80a60d9c1314b698cf617e2585c3290895294e0da80ee828b15840a28104917b016c52948b581223142439d13d25391dee02b82a50ef502ce0398533095502a630f80a8805f00bc0598c568bbf0d3c1aa8f4c8b93147480040b398fa02cc439825d059630fa1fbc0c90219097604880d9175903de152861f04b902ce63e802f1bbe02cc07b8c290da20fdc30f80a90b922ed2054c353069e02a22e4d22317590fde1608c28815342bc054826281ef2e1c1c0838d05661b2c04883f702d603dc61486d11d8e02440b580f7097235145da84bb174a145c7db44bb899a4d6a1fbcb8709720e041c682b30d9602441a8834f07ee133425d86d10cca18fc2ef8be3183e2c2c1ac8d45189622d45da44bb899a1b2c01b84b90122199c33285fb0c7e122461988630a363b246a28b99200603045de43f7970e00dc25c8381071a0acc36580910e560fdc32484bb1866308c32f85fb0912218c764886b274a35145de80c1173112ee395838d0c9200dc25c86cb0da2307c6368ed31986197a1fbcb870e361cb42c080910bda0e041c682b30e5a0e3c2c985ad029a319c030929f23ae1fa42fd886b266a4c8a07bc34f06aa013498240b398fa02cc07b861f06a60d3c07b805304c503de1fb80f71d8d0fde07b8d451e1103de048834f06aa013498640b39bbe31f407b80b301f212ec6ef8c7d01ee02cc1fb85c916d2187c45e4b6981f211cc5da8b6917322e9428d922705d619d4442888b110621e444e886b161b1acc2e992ec917b2c347df45c9961a351481043f781820242059c09107ee030423984bb09722dd45c78b6d16e2146c33a8b8d0a86172443c87ff117a40ac05945c98cea2e44402889d0b921aca5c8c5cb01652e3633a88851116220c43c889d1d921acc2eb80b289772e1c25d8bcb171a30ca25dc51b244e220c764900317890fde1fb84bb176a2da45cc8b91172712e48f59141205112ee58684bb17260b046194b9389720d3c9138885110e35143f988650fda187c053848704ba0a0c923800102222eda25dc2c116e90fde5868091071a0e2c0398533062241947ff821f07ee12e45ba82c116d10fde04881e1097648d41a8834f014e104c1fb44bb812207842398bb50a322e4c89c922681ef377c5868c7d097603da5c6c51d16df016c4744b0d806e01045b740f79bbe31f47e8809106a20d3c7fa902101ee22d60dc8b8c81ef377c63e8fd11fea40841c0838d056603e41a788b518162f5c07b8c3b0dba0d6458648b58d3e377c048851725ba220c76488b516ea23bc0608b6c916b145c96e888510ca121c2448741110e1fb4441886b08e602440fa8061248a4a748c9929f075e234c1358587116a3abc7818249260e0562810cb6917322e948358b949feb377c63e8fd1069e187c911825d16d24c745d24fd1807a351425d861f1f7f0d3c12e828305822dd49228c229eff499c187900c897714c433c838d071612ea7b4c0a106a60d5423e925a9ecf05cc8204f5182e6409a782c593204d3b1e6a28b949bbf31f46ef8ec71e0a2e54784c2bd17313c166a28ec7869e29ea722c17309ca41026efc0d301212e7e06482a6868b0d441a78344805f31f4288802f173d2d9e2888b6681ef03dc6114d6d89b242325cfc61d20b12d9e30e906c90e702441a8834f10e500be0288057173e00bc5c882c717750d162318412805f0d145b3802f00ae3d425bbd1e70b9e14fa017c5112292015c025802f012235141a8834f08c6104c0c980a7058e4bc43f8907516e52d9e1a2805700a22ecc5ca861d057a4afc5cc434580a22eb45bb8b9f00aa015c0178345058e2eec5b38bd1180614740d390110fe21fcc764900105d20bec60f8d6d096e3fba6b6c057001e21846054b7780ae012c0288b6916e60b745bb4c938a2245225cfcc9300a235b402b8b9501220d441a78b9f057a2e64439c46310e535b602b8091019a351616082c71801340e1c785929927015c0288f51176532261618c4d85822eca5b8c2eb16e12fae3dd87d097a700dc8264bbf8a2218743494b7185d22f2a25dc6df23b5024604884bb17590246160809094f7187c7e844bb94f62efc25d8c13008a0d4c1a7861f04c512ee0488b7114f62efc05f84bb17d6301c6058c1b177612cc0338bd297d701141a9834f1efd2f4e36982e922cd2efe15e8090971b1e9c20c4a7b812229ec5b88353069e013c131861f01220c6c29b80ef054e315a5b8c353069e01445b8862504c52df625b913696f31b4c9224b71812229ee15e8c12922f12dc85945df971e0a1c60f40f796fa0a1c6054091985203dc5fd80910bbd12ee04f84ba8bbf177c5e248b98af6470240bc4b30219177e45c8817059e2e342ef8f50902f029440b48b9975a035445c8bad112e29ec04f835306aa245c0d990c500b2019c02d8b7d171a2ddc23e802d009e0b7c5b9491791722eb448b8a7b975a22e43f4880914f6225c0c98bed170e06bc0d9805b17b630fc859814f006612c425c8c5723823e6c2b28c1306b2047253dc0d51759))))) (q (q (q (ReplayFast.packedGroup 6 0x27d62728178936f169c0e2495b8146027c236899886032b546db8ddd0336350a0e2c301045626dc1a08337067a0c040e2831b028625dc1dc8941125a24c44ad9289048a4bdc4ab495b92a6141c27a89f50d324b244ad530584d2480297bc26925ed4c064348cbca5f31d7c33143018dfe0c02976cab507ce2b32044c0891cf10c06180874f0e260d3c333845b1d550c061dc837102d60c027e9c3e7157a2a9c54a82690f151296362836f069e199c3328fd324d21854252856286030ee41b782a52756116c1dc8371023e24dc1b78143069e3b7c11e92ed060201c490684f709fe02f40c781eca5db0ee41b8816f069e4bb476f52f190163cac8a252ed926e0ee41b8836f0cca0a5c27b84ef11aa42b407452e181d22664038818f09fe49a286ec95f21ba26628ffc0dd01a2116437c89989dd7475c7094dc9886a3baa4facdc913ea0f944ad50dda02643740c745638ac61e3c39751778eba10dc995428d876247fc1464fcb88661d7c13e932a94d729ac53690e69dd71be40f44459886a116451289989d1b089409081789ac71c4c0b5837095c30b3469f4ad595aa34240ce8d1095ab069c7e54ad186e21c6408243cd95c20f9c55c429784f20a5a0a1c3b90862050c746836e852f09fc906414388620f341dc917715a20f3c6b18297003e050a3c5d1450e664bc214bd2e1079a0ee421883cf1ac62b5423791770e2a0dc4133871d0f163f7c4508eeb241a1bfc1dc846f09ee0d3c14b831b048a25dc36292ed145e269453992f78e6e4802978cf2b0ec54bb697892ed12b14bc6399876311b223847bb882f228a26244d08947134d4bb653a8a6d13821a9c1fe8e7ca5c7169c33352e1877210c41e78d6315aa11bc8bb8ad1060207c2964c68b1cf545de7468936a0272ec462181a517fd2b5610d822515a34b242188ad120263b9a568c4f909fe45da548c431079d2a1e5438a9115a2176456e4a918ba2173c56a4a8795122a1c2e68a90a5930ee421883711d1b1c541e74e5d9d1a39743668e569d1b1b4c3678e8c9ce339c416c82db1a7d4aee2cf84ab0b25050e2188eeb043607c40a1846f00e20324016805302f13bae11e8eeaa4d3439c965520d824a49a2139c27324190c5e13880b9062d4a8e1df920f012a495294ac7791eee0bac8c64be189622f8292dc6752029431e8638f74a2ef13c48bb406388e6018a91dc4f911a948d628788d497ef074c5fb413580ce148c09a522783a63b1a5bbc51d10c6219c764886b110e2ddc891520d84de00b28eec10f13d5476e37892b4a3931b848ac47e186960d343f051b59a3a02728cec7392236443688688daa14f467485387a30c361a528cec6970d32186c30893c8a31f15fc24b4b058e2a1c8c3164af796062bdc3538b049df73bec3b351898ef21eca47fc6a70f661b6446488fe948706ec52151779dce0f3c07e85c321dd45461c883830565427e3f99151213d457e89191410fbd427e44287de9feb21948af4ec5832e3b12350c5e5007a1a820a9d19d02a53b167c387f123e9208603388228eeb427c76290048d5701847fa40638396147407a81950bca43d47c393032156468440f88210eea10b43558803041a463485b815100c623f28bac63d16d1454644887f0a29b0bec358503189e640c28a5c5c30b823fc2521c51514853bee8da86d89def093c6904ef184d20c747784ee38e461c942c983970c9134961db928898db09c463647998f321c143cd44538eb20ea41358ee2889f114c1bb844e965f0fe41f38b2e937b08c423741ef8e7207bc88d499f9df63bda4c3c9bd130e0c844cf49bd86560c744de48e79cf6239c1648d24a293019c85b8ec9110612c48cb48239046465a8a1c47500c212dc95d513da16e44ee8a092369da300d41438ed0a273012c262806f013944de0d08db69033073440c43cb87c60f2a5c6c3ab17190d8e0fa836286d7014c1b55097835e257a82cc475212d3d4e2948f528c2f185c82c504f818a413a1a2c1b90689420607e908097f706845fd4bb78a2a2eda899c3b12529447609f918e98ef00bc63b4fef8a463fba336c6010cd943be05190eea22317a47b551058bd239e2871c7b50d7d437e2368928a1b70bec8e950c58ffe21b49db50b18a3a016c8a191ee826b1b1435f82e70c5e04d284dc5fb05064d5283cc05b097200dc83c929d21362214441888710ca3b243f68489090e474c7d38ed30e820bb4757509b806e12e483c929d0c5e14748c9918911ae173c365900923ba1ffc141909b0cbd41e602d887110de1fbc4038887010a474c19288d6903343d42f28195029e20622a2c06f0a8940be262806f055618947c88ffb246213b4817507589d202ca836c14d1ee141ae26e8f9aa0cb01445b35059847e19145b4504f81860a9a826c6cd09720bec8b3504b8a8244ec85a503389b21992818c68121d540ae23686ff125140862669358a00700dc3f68867209646b2800c861001e2d9a5bcc28716f13fd628b84b722a13f4679d830e8def1bdc2f491589f7f12d484e4f638c7e3d8c8064fb78a5a23527b1c3350cc9307e02a8c1e9e4313547b54f0989923daa763c5292239393e2c985b09bbf3d8c8f346eb8dd60c4a6eccdd903b235f26a2c3a316e9330e16982db1c950c5e21f831698db10fc9644c4b887e10e40c64c3f884a45da61dc87711c530ce6a4806719f5) (ReplayFast.packedGroup 6 0x12a4092809b229225041218435083a07948bb808d028612944db81d0950739e466c84b71cd9075e6f083c51cdd07464bb914912be4d3c543859f03a22b74556845c83a31d5c5418ad9156e2b1c5448ad715522b0454d869d07620d24242826911b23c5c0e881d71b952a0e2e88a8515062a2c242845c955b2b3c562848515c526de3e792e2894b0ee44bb895f013e1d3c96590af015613b427784f109e6143c077904f136e1f3c2d384a4936f143c737845d156e0f9c56d44a98772026c1a781c5072a3e2c8a4824303ca02340a18179012e494c1dc817900f60dc43a78731215e09144bb895f241e12a454a895b856e2a4a254c4a915862b2c56f8aed155a1214346831d1cb512a63b183b111c2236c41788bb052609a45558aa700462aba04dc1c5086a050c04d85030951026e0e284350286026c27884a9831a064449b81211d1a1d3c92982ab211d026e046809b200e24dc3a7869b09522b4a38bc2c31cb112a615f82cd1ccd026e25487cf01360ee40a181c5086a28941b8874f12ee0624081818d0b860e541a7925323be13e41219177150e164c24c822b241e05e403d895b136e2b645638ad715821c5c54d49b78ba22a145418a8b090a235422e495b95de2b3c5628ae3154a1c5e242891b187612f222ece130bca3a2204dc143038a10d41dc8a25013611740bc409b877228941b8874f0136256a254c1e50286071421a818d09f2062400d83b9144a0dc43a787171e8a45dc36287d10b4e16742544243838a10d40f2917702860ee40c989b70f9e090c5128189031a0dc42ce801b09f2140c38b874f0b4e1b14254c4a90bef192432e4243936e08bc0c989411332027c121850109e602ac00780150bed090e04681e5136e08bc3e787cd1332071421a824295a3145434942439282090c28a869884870ee40c9895f013e0664121804f209e02ac277850f01de0254045926909da358a121c09f0772494c1b781250e2e02ac12184ef0a1e413c906808b01dd26de0c981c5086a050c56889b7144a26644db816f1bb93bae04a86629bbb37740c98143038a10d44db8a25024a2b440468eeb0a2a144c0cc8eed854e03ba775c193015506667378e13033237826eecddd22ee1bf43e84e098dfa362a6eec19307724a24857808d15a2050c4db811f024a25dc1a78e09012a4374055850f1bb938260f281c5086a2b444db8143032602343e583b9251242bc04f811f024a25dc1a790dd015613b4277850f1ac6439c0458ddd81de0a9c6e4ce6f057e39626b1c6671f5e025c05e80ee936f023456881c5086a050c90783b906e21d3c0c9895b136d2b4e72882c31cf526de4db82bf1b6e37740ca8e0895a311740e24a99a34e37a253ec2c31b8926de7288db5033a376a129ce510437069c6da41c5877202340e241e5811a0ee421981c588de358c995408d84a63bb44a084ef09ea0ee40469269038a07949298125052e09cc9c741e5838a094c7768941011a13bc27a823d08da17da0e2c1c50b3e26dc0a191ff1dda250410d845b03ca4b824abc717048517de1dc920d005a494c0248178867317dc26686488437094c776808d09da086c05b80bc8437094c27784f507723bb44a0808d24d20ce41998fcb0cbd02de10d843503d902360e2859f136e050c8ff8eed128202dc22d808d045625dc18d81e5067a2b4412283b902f2133403c826712ae2a1c3e092c90e6e480454d8a990b9e29f205bc1e523fe07142cf89b700e202dc9704ad1867a0ee41a792cb06de1c4c76f827f271d2546219827b265525061dc811f15a1116e10d8dc884a71bfc1299211038a169c3e883b906de1c4c1a78edf08b61c549658eab271e19043dd4253848a47fc0f2831b12ee2b4c12982a512a1094e4a08eeb02d6050c08f91ff1b9202847ed83b9069e48349348253047a3b7c37f92c492833f6c77581c50b3e169c569824523fe079418d8977054a254419b8941241a08f49704fdb83ca47fc0a18eeb02de05ac0e2859f0b4e047c7ed9307016e3722983c4df01d201c4970d177150d2546497894325c21cdc7e5920104d62542970c933125e4bdc4a14ad39dd647fc0f281c50b4e167c56c8ad312ae45dc2e68aee951b0adc556495783ca050c8ff81c512b2255c2cf8ad30b4e2b640b5811f047a48340388dc90b9e2a32964cacb152e1e2c56649419282255c49692f7126147fe7768225229304840e04e8d87723a327edd0ad24a604940554eed814607140a183b9069e3bac08f8121144a063c10d84351b9213fc27885030b86169c7768edf1d5601c414b9269271d3bb637f87130eba0dbc3e890490f553bae0e283b908da27d20f2c6ff03c9256e5128189211e494a22cc23d04bd079619e83b903ca1d3c965861f08b21c743ae89b70f561f4222cc3b9067a07943a78371023e4b2c12c895b032607140a18097099a3bac1c884590156030c277807921cd3bae0e2833d07720794965874f06e2189404b822b099a050c19b811f032647fc32685fb12b612c40a6932b25c23bb406180590df23bac73c8e751c1245246c44eeb9fb64b240cc8eeb19814b266f28dcf1bc232cc56acbd3232d079632f92c512b6064c0e2814307723f2c115809702f2137c266812503ca02ac06184ed09de13cc14b917700f21b1490685f70c91079608f819307720d3c4cc80e9144a063c0f284ff052d)) (q (ReplayFast.packedGroup 6 0x399a31cc32b063a2c9a13bc73d04ee2d245a2885705231a2c56742778e7a1db476188f111e623744648857167a2d04351832b0d161b5a08fcab7156a1f1c3e7808d07fe103408f8b43168e2d2c19583b103ae236447088ad105e232413b8b291f962cfc13586a30c720a5436c84b70b4e2cd213bc32b0d4e09a436b82c92289047e55b8ab50f8e1f3c046840d052221347bb8adb16ca075c470882f023e0adc596411f811a10343e38b650f9e2d8c1958a7708ae119404d898700220ee47e58b5d04d645141228f0f024a047c616827695b7023420683d708521de412191850f6605ec05b8af716063f2c3518afe85232adc55a87cf011a115c232822f002210341dc882911b2075c5af832b15b63c3c0bc824500f630b4995826705212b6e046840d14e61f3c3e3845708ca026c4c383b9024a047c6168277056e2caa55bcab50f8e02342d183ff081a0f5c56d8b3916ae2d4c55b88d910152ade3bc884d0486461455b8afc95b72ad43e385a3011a0ffc1eb8adb166e2cec39991330eda49ba56dcab50f8e1f3c2d1808d07ae1dcc1128b5116aa1a2c3cc88eb109a090c8c28ab715f5089604683d707621ccc1129286956b026c3e387cf0b4602341ff840d07ae2ad458d8b1f16322c3c58e84290e6646fc35186a7162e3f2c583409b811a1194008840b0772095c7588125023e0254159809b0156109a55ac08d07fe10341eb8ab495b3461455bc17b016d2ad63e387cf15b22ad40bd817d016e2bcc55b8af495b32c545898b110d161cf43b18acfa4da1e6255acab516462c9455bc7370ee63f547614ab5a30a1de4428885311ba23d47618b21155f1cdc3b14aad8e6e2aba109cdb51a72084c7004427884e2aa616089d3858e38b24a8ca4312be18b20c3ce19030e354a465c93d1a9909de219895104ed203e0778aad01cd202655b82b715510f1e5558d4c811f232c6888d09032a347a008c011024e45e404683b9011e118c22a817905320a8c2d292f926550a660248298852f3b24404408f8022049c2b283c7029a08ac0479155052e36d416d8dc4852f0d5c14b8e230e430b6c700429780720684407811c811f02341158011024e483c8bc83b902f2023c22c87510816257c2c0872108ae4caa008cab502de0042049c0cb173d0046008808d156a0d9c4e983c70126413c2328a8b1a71024e0468ab506ce274c1e393850456023455a8125081602ac287846501dd0046567801101262ad40928495011a0d9c4e983c7081635347478c59015613bc14b4acf81262ad40928495011a0d9c4e983c708160ffc567809f015613bc27891a515b23a3c62c82979c7a0a5c16a8e58852f2ad4049808d08aa0cf41a0932b052e198256cc0ab0a1e08ac0a6904f15b2392c7118ea11bda367402181cb15ae05bc6784ad78a3a2b5a56cc22b029a180c6fc8e471bae35ec28e81cb02de333401b8ad7897240fa567cd5d1be235324cfc2c3133d2b1e1618d38958b399415e8e48958710d40f84ac18586489255ac3b9045605e4045808f241e024c04686670f9e2ad255cd26d250d2ad62d486630ebe0d3c22b8af908b2190c1b9871911bd2abe3b983b124e12aae6dd81a11c250bf617e8e22953703c45cf80ec93a7024c11583c713a6483c333834113eb0b0499949d3878e2a6c046459f9b8a274c6f6456388521a8c8df4093811a1194046822b0772025c0bc836906ce024c4fa859f0b4e0f1c20583ff081a2aac2b187c5155e137c0784aaf823e3dec05584ef01360a5c32f456384560e6408f8f7b012e0d3c3e881430a9602ac07784ef09e213cc038856304824832555c4572656320416a8c1693eb0f1c4fa8e2d0592399a4facaab011a0ee41b389f481270ee4092809302f12ab628780aa9557119c0464aa78a3a412a54dc36718392a2e6618d5d15130b5469649878eca35bc4c34a85811a0da408f812507fe10341a7875f1f964cac13c85050a0e1e3c7d28297130e1d92283c50724a1141628284ff005915762ae8666927f0b044cf455d9d82197214cc29908b113ae29384ea820b0514082855d0b5124f682e8e1289eb03c45218178884f34e415e8d2c878f023420683cc84e715742c0409b89ea13bc139408d8772023404d8391045611ba121c427078d089693988f083cb0fa494341d1929a004401641c5927a24fc0164143812e08ac2a580f0813702340a187cd1e8a1d2c04d81d1044a090c0e28435072a07948bb834f1f161f2c543816f01e2039c2cf8fff0a5e45642c987250f5526de353918c828707440468143136e2a141658d38950b02340a182bf136f17ec56983cd8de21a520a1c09b03a2089412181e5011a050c1e68e51077226dc55c82b7155526de96582c30c3e39ea1e6c09b03a208941218143079a0ee49658257048a25dc0a182430136074411292ed03ca25044db8a8515da12945514a859fa60f9c18e8a94936f2a9c1f38aae92831cdc39e8aec844b089494244a9876209a414944a5863a4c120ebc3b123c107460e8874b200e0ee494490af0f561c943e587cd069e07141ca8f8b1e8a090c21a81e522ee0234543859302de3ffc077850f1b150746254816f095204941dc897701360d3c0e283951f1645244af8243011a050c0e882b304ae091485780ab0a1e03bc82781d7156a2af455f8ab90e7a1a7434691f683a30d3c0e283951f16) (q (ReplayFast.packedGroup 6 0x157c2e2495187522c2a121c773048525061dd8271056524c605c8f2e925b3dcc80248fb8c4a13644a748418a1a1bcc30d88410d31226e269908c913312e402d90031002474a44bc0371fee46b2323c0770c8e12aa449d1eb1d5e4a722e9c5d31fcd22067b5863f1f0521862858fb690a7016c4418ec921b52146030901f0109213e1b38a7a90831e84397480f821e0564798911a90131ccc938477b83f245f23b2c3ad040e45b48f0472b8e7e0fbc1ad471f84121132375c7050e1a15b236cd2a3048a3c92340c185017207aa0a4c14923890de609d81ff06f110262048fc08c731cf41ae88410fca224c47a856d0beb1c343cb44fd825a04c41b381c289cf147428d8d0089ab12d40864345896a487a139c34504e611e60178c7288b712c4086434584e630a463e834f01ee03747058bac84e709cc61480dd06890d4e22d87f0868b2eb413983450d06097401d8c290e561c6c1c083530e5a0e3c1a784790c5a0a9412d805302f2160465c447998520d3c90182e11825116e76490d4868b09cc0728c2885cb19ac294888084e731cc1398c290122226c1a282c9059a300a139c2cf1759097612e80df18510976614809101c631ca01dcc29007601e607180df081900ee614825d04e600ec03c877b05ca2f4406891cf04ba03445dd80e517f6433c5f84079983e09ca01dcb8704e630a407282731852034412e850b07160e3c1a8835503e200ec5dc8c1f179e1dd45f3923b032100ee614825d04e6034422d80790075116e0c98197112d01e605482731852135428585e30a9e13f423d80d1071a0e3c29580791f1201541aa8351071609740f884f903222f145ed877517d900ee01d845b029e307c5ed445b88f23c7a139cc2918e600bc12e80a50ef60b84139440d812231ca172c03100762dca146c5a10fb1097612e8bad01ba31ca12ad10317c2139a092c50d222102a637f80a9024a30bc1468c01059e2e6402782550cae4eb2146c0a90dfe04941648c2e824b1bfc05486830de60492054c2bd051a1a0c01780a90de63032146c2c301520af460d40a9851a1a0c054802f0de60b045d4428d85ca029414642e586a60d3c206865705ca098a206c353069e096c172c04f05862eca146c2db189909ce1678b9484b3192c32a80b284ab013c96642258972491a0ebc1f30899050e3b68796824b00bc612410590c2003c261903709e61a0424884930ab23fc204dc4b9006e016c28e86890a82459c5539247110609a41d78ec91de202bc414808d885604ec78b408b89722a9a038c05b23ad00461dc808d081a102c008874f0136022c1158179024e0d9c0828143024a203c0508457044a4cac038920d0bea25440788c1f0a5e18b428688d482871d8438f875d0b5225440a187d0820b1194046408b82e60044046840b07fe1034232808b05ca0d9c12b81d7020a02843b28f07125a0cac18e895312621bac77941d784ae0d9c3a783d7005213fc2b1818f011e250c4ac895d127224bc4a08ab903ad041613983b9011a0b941b3801104b20954045845708ca026c20583ff005a095412b874f069e187c312861509ca213c14693ab08b6041431c80cb173e1be47458e150bca202231cc1030e5e170c36c445b8c72116c06581f088b72a6c1e3428d8c961bf41468a9b08b63a3a427cfcb0cca1bf454d88379d1e1be616182cf1a65116e5d182db184109ce1dc808d05ca0d9c04584570136102c1ff834f003601b40348fe922ee116c37c8761011e2a1a112c47b0902140431686f10425022e008874f011a102c1dc809f008a02ac04584ef04e63c3c112895084e702342058045015613bc045895f013e00443a7836721ce09cc04683670816011405583ff0116004404f84ef21ce13c404b80bf08ae026c2d481450db307c40c64639811e040c0c685c327561d3c1a791270519158e23f847b0b01141612c82550e9e0d3c87385070a0a09da172c011077205bc787428d869e4cac7f4828084ef1e3c7d2422f97fe32141b18c68844b17d4906421388f613bc34c862c823f44cc1d88f3e81371f3c046840b07fe10341eb809b023e084c55d8abf157a2a543458acf2265084e08f809b0f8e1f3c04685a3081610341eb822510a2213c42988dd11f623d41098fcb045e09dc5528aa3128e2a4a13bc80b151908be5748ac915d61cdc9434213844a214446e811f01361f3c2d1808d0816084c5748ac903ae2a7a112c11f01361f3c2d1808d081610341eb822515d22b245758aad153d089608f809b0f8e1f3c046845708ca08bc20583d7088a0534109875f1f964cac13f8a8512b60cac6da8e01056e22648c28ab08427047c04d87c70b460234205840d07ae084c5508a9d152e2a9455187370ac5084e08f87c70b460234205840d07ae084c4a08acb044a2b32109c21310ae236446d8f7711764a1c5738af10d4610a48c4421395ca2bb42b18aee823f0234232840b07ae2ad455b811f0e7a09dc3b9928711e223ac47988dd109a20dc12182130f8e1f3c04683d710ae2c0456c8b6084270cac3458213024a0d9c7338a35084d084e0468465045e178c00883d7088a0ee40a68f0f048a0b94052821284ef2adc08f873d156a026c3e387cf011a115c232822f0bc6004420583ff07ae11141dc814d04ee1d7c7e5932b04ce09fc5428f0f02f2091403d8639051a084c5a090af0d16) (ReplayFast.packedGroup 6 0xf7c4e34af587523c1c42d8ef315ea27cc14a8f2b22653bce1d48ef295eb0ea41bd826b15ea0f7c4f74f0791ba20b4899829504d62992779c41f07be2bd2778c41f07be112a47fc42d11fd2fb61228bec956b12d482a4277886e09da558c037240d1c1e33e8706877f0efc55849318e8a2ad2340c2150d011c361d4870c86770cec4984ec1874a3d7a757c3b3252d2cbe1f98b2e9d1b00f424446158c2a4242736c6252425382e295937e84870fa4121433984f20ce26f8c52d2391135e02692fe862f0cd418b404b89ae012a323c5310c8d37760188fee9b971ba47b1466d8cd619b26e1c5171fc135be01992a0823307d408c46738a4a19ca6b1c9f3056e27025b8c967056e25aa128cb71133609444c54c1b9836288a69fc26904d626ea693c1d91b9d3466277847b002e11f40c38a35215a2c12601c47b08fe04a460143fd87fa0f9c49c4cd98462089c4a44cc387fe141213bc50109fe0e54218827698fb28bc2428a5c989b28845308485146130ee4dc8485136130be4bc848512e1309650c865113210876221821d1c192506609859513b6168c51e8923040604f44a04c1b890a291252aca55090a28aa609c47b08fe300e3a885809217274408a8a22821f242c4e6810f122505f64bf817d13e13006191930497f7126c5314bf188f611f45f782c91d0a38546f18dbd057a08dc01f8e5b207a030c6c94bef88f638f25f6c48108f6092c12689dd14ba2f9e3a7862c97c30cb43448e5a97731a245dc4bd192fe24845368a2b13b204ec8e34bcf822636f259bc3c5166d2e568988b9497970a949674b2d9fbe2cb25ddc50109ee10cc9da4bb984a238fa5d9c4ef002e02aa5ccc017003e08ac04e4b7589de005c5ba4b959a9e0b1c71f4ae1a49e0b3c5704b8794aa1a345374b75844e02aa5b9c7490b011ae6240847d0d723aca5b8c24b049a27525b2c017003e3c32130c02b002e187c1304b639cb20ba46c84b61805e31425afc75d0efa3e92395c3a10e552d7650587c514e92d5e1608d4896ab2dc469f8d3305a2349a5a9ca7307e6282a5a8c47b19c62d2e23d847d1d1212dc7414b49802e007c8694b479d9221ac9d24b4584ea19225a1c32d0652286c32c89a096831ffc7fa880087c727241f189e0967f43dc4fe4b3d87b60f9c5064b3b87b60f844e44b3987b6243a59bc96b13d207fc4864b35965a27741f389c6965b0f841fc89f6916f0a14145803712a61224033851d0da645a4952887322ce220c3ac88d305de3b2445b901920112cae36892dc96530234414828e964f12cc291803d090e4644431832123452c96259909f1e292c8e4f183d913952c868a783c0963f08dc1439142963b28344ee83d913ed2c6e09e83b31e921d9a58cc5e5162b48a4583d0bf11052bf617d91bc8f372c1c57e81a503463422375c8db11763d1c47088a90d961a1c3ec879b0f260ed41eb870b0dd618240838b14962f00e469c41438e66050a58ac24506d9085e21a821708dd2c4e3b68ec296233ce45754b0f88660cdc585c22b1f452c1e9798d1e96071e0c3d54b01858236d257fc2cf1b850df6399916f0ece0df47994afd95fa44dc6a14afda5e6346257dc3b31e92478257bc0d1179520fe39f824b06b620fc5724941874a043c39f83fb1e350cce199894095eb0cbc2254af3830a0f52578c7510b652bbe0c2843b08112bb61d98f3295d710842254ae99f460f5c7924ae784d60a52572c31d25252b8e1648cf095bf43242574add87662b6a1bcc9031f5224d44ae8943074a0de40898f192521242e08a811112151d0e3a1824f16e92b6e799876695b31d7c13e839c959f19e436e86be816f04fc05b499fa0520bcc29491088e0f1bc43ce86928c17182c383860e927f1dcc8ce48d1933e24fc4684acd85823962025c04b1f9d2b2e3b085b0957f0d9c9b78b6c957b0d9c3d392388b3f08b404e419b828e164a01cc19b0072167c6ed4039833606846e7803901be32ca2cfc19b0342373c0528107007232cc272859f05a6375c02482ab0c3e3ebc78540079d9219ac42380071dad04263b0875f094d033e379852b0992456201cc19b157a37a40d08dcf0072033c6b5403983362afc6ed8107014a167c55e819b1bd22afc6ed81a11b9e17ac26f915b09f600e41438dd70c3e3b5201cc19b157e376c02d8abd1bd200e40d08dcf0bd62b2c26f850d1ed637bc76b88010fda1ffc6c58de508ea3f740408de10212226c00682371bad2b2e0cd8abd1bd22afc6ed8107014a1bcc2cfc2db0b3d2afe0d0819b1b9e2af40728de8957b066c0d08dcf157a2afc5658de1097203340864acb97de2fb48234ac988ce1e9c4944abf83360b046ed4abd814a041c167859e95771b4c0174ab7864247421e6c7a707992ad608a835c956304fc2218ec0955b06ec8564a9d8a0213bc54e8698954b13bc27b88d483df0e9c0f74aa38a02120423f84f70c461934871872e95431e743d18fa4953f1ed43e94a9d8f421ea47d24a97a2a23f6254ac74b06e12a4e02681af14692a360d9895e950f09a41929144908b09b435686348beb050495d456b9e8e22ec2fa856a8e1b09a4191828e8e1322847ef87d48e0b1c3446c87670e0a1c2442287b28e1b3ddc44a87b30e1a1622542c42122dd29ee23687d694bf01bc268809c930f0b54728495b85f622624a9c05b0a3a00dc25c8a5e8b8b)))) (q (q (ReplayFast.packedGroup 6 0x5043e582430282251c277802b002e007c27b80290a9e28748e88a87069e0e041c589cb161611bc1d3891103ea087c113896f038a04ec4074a879442286c5438c31064226ba618c141048613dc4a384ef0a9e28548e88c35077630c28e8c4ef002e103c3d384671b0b02ac54d4c358282251c50a84f709de153c1218481002e11fc00f8d84950f05045108947142a286c27b84ef0a9e090c240801708fe007c5438cd7186a36169d58aa10f4a0a9c5878c31013a11ac0774cd7890211f434f86a31d66286261ac3bb0a02120423f84f718621e948d78c34986310cc237821f0ba225ba543c1411442251c50d84f709de153c3ab82430a02120423d847f135e1b143538c3518622a843d282a71b0a2a1c1418b450cba17ec3a388970c5a0aac66b4a87943a286c23d847d132232b49af826907620e141c8824508de2c2c543821f122220a4046896e8487050419b89af08060adc4f14141a3a2050419b91fe8283477c8e889470f8a1d74240847f08fa05044d78eb504861ed446f8593071e1cbc3a6865c848747443e28141135e11f42408eb5086e0c4413886648283477c50f91d1143a1ccc21b8141161624447c488d9109a090c8eb846e848713fc0158017003e00a410f822712de07140c582431d7e278a8ebc47f08fa0e1c2c94141943e474450e87330f8a286c1eb8467028224441488f8895d31a2c3cc4141a3be287c8e88a1d0f8a286c27b894709de153c21b847d029a050482e80111322272c19282691cbe398c574824f023e01848eb51df943e474450e87c5143613dc4a384ef0a9e10dc3ae848108fa477c50c8eb5135e16c4115905d13220c941348273023e01ec8ff80ef1f462a7415351ff935e119415b91f79fbe278a8efd1d1128e1f1427b84ef0a9e477c2d8905d867a14042778095045641728efc62f23a21f1433251d1928e28545108ef3144228542e88e2b12dd3bce2e68a12928f30947798a1d23a228844a383ad07660e9c4fd8911139600440a0813f142617644b74947943a286c51091df13f60cf411887cd0776287c399876d0ece236446d8f771176251c4d7843308de0f5c3cb51df943a286c510848108fe11143e9876911ca217c8ef83d707b6278c1a8878307d6272c3a5872f072a22828efc425065a112a8e8cc25143628743df8a1f0f8e27ec39983ad0ece236c34588bb07e61e62779ca1d184a199c6128a1b13223bcc4fd87cd0f8e287c510873322661db446c88db1eee22ec4a389af0bd210cc19b8a1f184a47443ca8683054e19941878641062547461188c250a0213bc00b801f07ae2c2c04e905d81de1a641534ef393220ec46128a1b065e09cc7798a1f0f7e2884212876911ca217c22593ab15420f5c3a38b0307b6278a591c02b002e007c01485a31222080c0fe81c512de45245778b229de7111450d879122663f643e988e510be3bcc4f187890f5e272c1f78f26984b30944c88a1d07621f3c3e487c313f6287c51084250e661d9c472885f23a24172612ca1d050630943e787c90f8627ec50f8a21075a1ccc3b684250ece23644728f7710be1ecc7bd869f135e0c5c4b785d91426167448883f3171947463e7832913f532fe8e78a2c997b32f42598cbea39f28742428a58a3932444242891ca38f0fac8ae51c5875a0f648ae5131869e1d2c39747798ef210a4240847d136e1ecc89889aca34f1b4c73c49cf93be17344e75189a31227628d2c74b16be1f5a8c4c9df090211f44db87b313521a7c3518eb313ad461e1f589daa30b437488d87670e6e27324fcc3db13f145de212841f13f145b671585aca2b3120423d86910c5945260948562a287298489bc9790bb228da898c69f0d463acc50350f7890211fc3d290f70e5d449e00b8029128604b4180510991ca1da27a6c47b002e11fc0148f4d0b01440e1c4839508dd43de27f80290f06063c4cc50dd8246436e3a48562a1a71d245af490b92162522867c2830056005c12d848108f609443a3862d0d22092c4ec4f1ba19e3c6c53850cf8d4e1ab4531509f859639427e5ca451496274439a8fca9e5b0ec41358f2ca12317442e689831c5628fa7fbc4b51fed41761f9844aa0ab07444ae504b87ce27c281ec50109de1a6280fc6830f313cc636d8efb0d061a7c798501984d6451269ec6cd1a793fde2598cd29feb1ce47e54b1d87c62c727f8ca5d13aa0fbc5024fef934a1a1c4d04fe987f227620e8c02b002e007c01481d10d0e25525f3c48108f62f9a7f0c50109022e1c12b874f04253f6e3da8f588f5f120423f834f0f5d3c1e7ef83e39e0e0f8a7ecc75d0fa53f560f5814a9fa7232436a4fcf8a761b525a2c48108fa2d127e5c3a7230d085e27f80290322085c0c74fc194ea17345254c6d923e249c48c8c6d12453e261d9876687570ecc1d58a0a9f071cfc39989da98db1ccc7eb876d0ba224147bd890918da173448a4f7b8d5a46327b1c271255d3d7e72b86031cc935fe1d6845110b623743b387330e6a29726becd7d096635fa715c47f08fa066a714c47b08fa38ac71484b31c4d348652e8a0514b234844ea4b87970e1a2c3448a5c9e930fe47924f3f80f63d02798cb050f753cbe0bc81c1027e0402795c13f15853c7e2e78a409e371a9453449bb8d4626ea462c8c7118a23747bb91331382251c53a4f19848a1a0c3164f0d91ca217c7794f0787de) (ReplayFast.packedGroup 6 0x1e2409483e30b51049e0938c128b5300a427f818f149625644f98207083e16a449183ab089a216445d82c30f3116a6532895908fe007c27b85f5147a126c68c82190b9e2602094c0230eba1ebc3da87890ed6090c0e285a90252048475887098652268a094c9f3083e292c18d847f08fa248c1d58209089a216445d8ec3145a04a475885b11346164c1918d61138116a63ae87af089f1dac1f1c3ad1011090e01187bd038a1d745398a4d075a1da446c88db11ca213441d885f07c6113c38489f7083e11340fa82010412260c49284430b5227743d7876b048516a618d928b03de091408392a30b511c261d687bd06361d74240847f0f123c043d787310e9a277451781ef12623b04083895d124a088c36c85a986522692227c7bd07ae2cf44fb843d0e110f8e0a080a90f7a29cc52683ad0ed2239442f88db10762364426875d090211fc23e8a5d090a28bc75689dd0ea23c0439789f70ed61edc12183d707ba25dc4ae812906e20e1c7274243883e3df4226817b03ea080410489831c1a2492011c0a90282008c50690d307e22cfa011c141141607141218a050d3a236c41d88bb0046281424289fd090211fc3c48f01087a1d444e483e325160c56301879884871ccc3c8875d0ec6236c41d88bb04861e2421e87af13920c541f1c3d7079d0c5694581e985aa1e620e2c0a9028211f40e28a0b03d2192c50383f1141a1ccc32b86ff131e397c25a8f2c8487283439989e1167a4a1a0f4c1c50282282c502848513fa1b9434e88db1176090c054848513fa434c34e88db107607a2121c0a921a62834240847f0ea23c04011c02313c107a65069063139227841f187732516180c8ce41c58282120423f81c503ea1ef40f48a4b149a0eb439982430dca29143b3848511ca288c42f8ef113d23c043a889d107de3bdc5758997136a0cfc13892fc8487292c3de8a4d0e660eb4054875d04861d9c51188db11ca20ec42f8ef113d21e2421e87af13a20fbc948918108962bac4858919084626d44ba80b9030a4a0a0f4c141038a11f4100844f130238ac51e81e90c96299424d86ff1cbd07a622781c5040226041048923027e081c4ac81f5062a048c9078443090211f437f86f10dfa198c1538eb503d206146b1444f838a082410081f5075a1da4472885f11be113c38685a88ecb005c00f86ff0de21bf432b82a701de07c409f809c8e1b110c37f86f10dfa0a9c0f8813f0b6116a61d687bd13063bc44b586e520c5113e715859912090c560a081c5040207ce2d48c2e838b02a40a081c514960eb40f9824314461cdc3b388e510be0c521f8c74716bd0c56227845107ae107c7ef89e88487292c1d6848108fe434c3a68a4d1e021ccc4f487671e723bc20f9ca4b075a02a452284850e6a288c8698d7f0ece0dec211842111b225d44da88ad1c561ae45198315148d07163de81c507520eb41d583a1134629cc49189db03ae27cc3b983df089e216445d8ec3145a45e412b802314b1075e3ae848108fe1e2478087af0ea232fa0e2c7bd038a113c75b845107ae108420f81d71386259c4d583f50f120f4449941d78f7a0714228841f1d6e3e14831896b1c5644742d841c58282216c45888dd105a1da40e2814114b2120423d847d03ae29943288eb513461bfc37886fd13821c3476c84b91ebd075e0f984b5245e075a0f9cae703af268c19f847b0de21bf41538f4b138209b491684b31fee3d7c1558e28838b216c46e876910ba227c416864b14ca195c4d1826b052a12e42f34141928e28540a089fb0486075c50e83ad07e21ef450f876503e600ac00b801f00523bc42278eb713c60f5c1fa896f0f120f440e24765943e27ec50e83ad0056005c00f8029040e08040e2896f08861da4472885f1de2278c3c48af287e327ec50a8a1d075a00ac00b801f00521f541f88207040208240e2896f1222401c57789cb230a278c79c88a687e328842128a15143a0eb4054848108fe114442d88dd23c228441f88ef30ec21e9437f8e5087e330c454341d7928e050412181d713f6285450e83ad0f7a287c3b288df0ed2239442f899107e225bc8be83d707de25dc4e543f1928e28540a089fb0486075c50e87bd143e1d9446f83ad08fa1da44c888e3113e236c45d87330d9611c40158017003e00a410c83f1038a0fd43cb85e71c321dbc3b88519227e4b6a1f8c13f0432048c1f849918056005c00f802903ea081c10081c512de048c09f83f1a41e264419183f08b5338ac2d448df88fe11f490447658b6627ec3de8a1f090211fc3b283ef07be272c4f187511e011d9650a8a1d13f61ef450f8911041245c4542896f07e30cec4d741d793f628545108425143a1f541d683f10eca244410481d68ecb28545108765142216647794765875a10940158017003e00a48f0876511b223940e2885f22fe08044b78aef13c64a5488e89ae87e32884054847f08fa2a1c61883f1200e272c1ec89e315de25bc46f85d914250fc60158017003e00a41f881c498630f5c0158017003e00a486e8977038a0fb44e54a87890200ac00b847f003e00a42d9874915961cbc3c189e307b20f744e591490389090e0a089470fae090c0a089470fb1090e121814113f6251c50e936b090211fc5af8aa10f4a1d2c4e591f72236239442f83d9114e39ec16a8f24848705044fd8a1b065a09ca0a0c1410f82)) (q (ReplayFast.packedGroup 6 0xf5c011811f024e1f1c10e812914160f2c50441298046047c09387c7062a08743a283d707420d6c536911b11b620ec45d872b06ba3b04122810712421e641168f3705aa26840e2812925450d6e08f8023024e1f1c18a821d07ae0cb41ad83cb8522446a1adc3a107ae0d6c49183cb10b222ec0f4879887970c9422589c1084644744c0435b8742044c31c433b845a1b6210ec3d714de29cc50681ef020e044c492822d043a0c6c19786d9134908761d38a0d07ae0d5c8ae842313064b1c10e4325864e2baa18ac141023e049c3e38325141a0c541ec8fdf13ed0c963e38324849f093c73c432586ae3c1c18ac47d220a093e2598e7483d31a2c5364129866a26fa093c11f0046050427784f70a9e07a45378a4d0a7604a453987392236236c41d83a707ae0d6c3ec84f709de153c79389a520ba049a100c12b040e16ca0f4c0230fb2047c0f48a4b14920804524850109de1a6434583f91cf5080688d88db10760e9c39f835707ae0d74100840113d21a2c49f4201820e081c48541e9823e008c3ec84f709de153c1008a6d074e1da446d88bb03d21194233850109de005c34c8a9b015610041e589f083d3008c1008a6d0282047c1ab850109de11f40f484b309721a647f48e7b1e4e3c9466d89a105aa0abc7284201804613dc277854f028214ec28084ef0d321a2c7504127848a14042408127042507a601184f709de153c08f8129965a39e2093c74d0b65047e01181410a0213bc240847f09ee04a408f87c70a9e049c4ec8f8313a2276c29d876311c2236c46488bb03d239e434c868b07ce1b6c4e382d11e02188c72441e988ce11941eb89d90a0213bc00b869915361a2c055879508021dcc4e3412789ee008c277811f0f8e153c3ae8501002e1ebc3da8127076a1d3c23e836f04ae07a46568ee3072e00442d8411f8252008c3ae8141040227243d7878913c207a459e811e840304a41008023028207a41f9811e84870e141db8cac840304a4100802313b2140427786990d160fcc73d4201825208044e4802313b2276c7c183ad0ece236c45d83d715d108061eb80230282047c0f441f38e660eb48868766823f1d743d787b5090211f475a8b45023e282453689bf13420c8c0e2411f8eba1ebc3da8b4508fa120475a8789023e26b44e089ab13123c34899411f8eba1ebc3da8b45023e0c9c192898e823f11f4240875d0f5e1ed43248267168a1edc3c4847b03e6282c4c7873322660ec408f878b11c212e412288c91e6107ce0e282b713e5071639983ad16221d9a094c0230eba120423e8a6f14e627743d78129141a1ed41d681c507ae07a475a8b45138626941938aeb1e72202a0e2c1c503d31d3c28084810426095c33241c58eba1ebc3da8a0d0f1227dc537848108fa3ad45a289c3064e0d0c59e8e5082531d743d7878913ee1d3c0118a6f14e6120423e83b502520f5c1b7824504ae269433283e506563ad44ae89c324ca4bdc5174129804629bc0a0850109de005c27b87c7149a153c29d8e79024f1194233840b0d323612011c7c50f86090c01183f30486008c0e28127025207cc10081e913a1081e3a685628403008c0a081c50486049c09481f3075a1ef47c186cb08e211f43b488d911b6238c45688bb113e080449a820722de2a142f3879706f626a425985390e161dbc3b88f850c6e212474e4201804607141218127025207cc0f4c3ad0ed2236c41d872b0ed2236c45d81e883e7292c4ac89db040e0e840f9877b089a2604210833b138107ce42d8859107a22ec0f4872a8253090c0938f830046071418d875d090211fc09483e31496276c1d081f313e61e24780843d0e9a296420f844f049e080442d883d062a1caa20fc43d0f12008c211841e84031134100841f95e626020f9c41f03e629642279287049f0e8447888f5107a217c395844d03ae091412781f512464a8c4d1444f8742041c09189eb124620ec42c81d683e702a4240847b08fe1d3439781f3048a1cac3f288f5250d0f8e12181271f06008c1d687670252090c0938f8301521d74240847f11b622ec1f1874d0e5e1dac3cb43e391b6090c09381c511761ef43cc82d50d1a3482094c243024e3e0c0a080230f7a0714240847f025212141f18753239e2cc4780876915720c7a1f1c1c50046049c1f188f111ba113c88d86570e11113e77c89da87c705040548243024e07147c1875d090211fc23e87970ed61cbc0f486fd0c460eae72384b31c8504a67c180a90f7a1d7451689cd075a1d9c46d883b11761cac09486570652264a0f9c6f1160904a67c1848108fe1d4c513872f0c061dac3ca4127848605040548023038a04a409381f31836113c51683ad0e661d9c46d88e51176217c1d5831f0f120f8a227c141239e1cdc1d6876711b6239445d885f07563b0c18f876b07c710141e88c2f040245f21d5c77305861e5218fc9e5090a27b20f9c75d090211fc3a88f010e5e1dac3db87b507c60c6c0158017149627cc52c841f0e761e5c47a885f03ae248c8bc825f1f720c7c4e041d787561c7a093c1290486008c0f98a4b12b2075c4f991cf14b2081c20f8a2d0e764a1c09388f51246217c1d5844c83e7008c0948243075a1ccc3b388e510be07cc57880a90eba120423f844f0e5d07ce1d68141024e16a43bd81f28b53250c242894c8253090c0a08023038a1d7432587af0ed6) (q (ReplayFast.packedGroup 6 0x1f3c8f8422d802e007c15380ef013a0eec2378bbb023d057609383d7004603e400b847f003e11f43e887d5068207440ae822d077a2c2c0918431042e07020aec023024e1f443ea834103a20f5c0ae8295161610c41fe42958fa21f541a0801708fe007c23e822d813a0eec23783931c9d074607880ef0de2413a0aec02302b9049e01185ed0fa21f54093815d949a050e8488a76824f17b410f84450286049c5ae8a4b0ba226020a1c3410de204a65ba8bd6824f17b423580a900f62e64328873308fa11fc011822b0b62164c09b81f515ba31b207cc0f90bda237a07cc1410046313407c81270dfe31f465f8017003e04a437e86f1054e03bc0ae8b3f0f9e306c34e88db11761744617843502860f5c7d18f4308dd0576399876d075a1d9c46d88bb129504a607c847f08fa04a42a69208825303e43788023024e32fc0a08c7d0e6603e462681290dfe1d8c15380ef11b23ddc0e888db11761db40ae879283a31db43288a511ef60c4c61d415d824e32fc0a08c7d0e661d8c470882f00f604a407c848108fa266c33183b10d72192461d826709520b5414a4129824e32fc0948a270e6e3f5c07c80230282313463e876d02521a7c3d9918d084a10bc4dc8a05185e1f3c88e85b282531a7c07c8023189a32fc0a08485024e31f43b6869d11b222b47bb87b3231a0dec4d886350d7228a2093c0f908fe11f43e4920881f3008c6268cbf0282140427b8a5501f2049c59f83ad084a047c34f91af0252121494688d911b63ddc41d87b30ed6087475689cc825310941d68a27155e23647bb87b30ed608744ea832d238d049e07c80230f9a13dc277854f0a02047c362833723a22c3c2d9411f8cce2d1432e40f98cba32fc0a08c7d0e66008c626876d14aa1f443e9866707760cf45a2869f177626f41eb80f9144e1a1c3ca88f111d623747bb928d06ee460a07ccc7d155e236c45d8b128047057408f8129197e05040118a55024e1d74240847f08fa199c32e8eb5168a1a7c07c8c2f0f8e1ed459f83ad084630ec19382731afe1cbc0fe8731045a3bec04a853703a108b68e4891281f305742f48e2b023e008c32e86670252050423e85af012a0efc07c937c82bb04a4011812709de13dc2a783250fb241742d94129823e140401184ef024e1a4c3ae8141090211fc27b847d0252153c3ec822d086e0c5415383250776417432e855d1d6a2d1434f87b50e5e1cc43a8833b030a16c403d814702ba292c52489d1136a25d448c87550ec60d1c1d388d911c2023446486d50dae12cc1768d9882bb0d6c53689db1302248c7e783a502ba204c463435b8ec6238447188c91e063f3c490897f06af0ecc0ae41ff94b224745228979076607fc56d433b824e008c08f8b86864b047c0118666862b008c09387d9023e47c2094c023023e120423e831502520e443dc85f6862b17a42d185ed03a2032406a8b4883a3047c280802309de049c349814108fa2e1c0c2c185096a12cc677418599d212e474b41298046047c09381290a0213bc349875d03a20612101cd1d0ccd07461c38017003e17a42d185ed054e46d407741858f8e008c08f81270252140427786930eba120400b847f003e11f40c285e90b4616542f682a701de01ec04e831f0406074432e829f1d6a19243da872f0ea215f418a8a0b1282256218ac73b0ec6239442f83151276255449a893314f20fbc19243158e761d8c46d88bb10760c544e4890f074e0fec8ee431587ea1e62101ca73141a257451f89250d3a0eb409e82031e6507460e8868714da282418a8920863f29745028a59123a253418ac3ad07ea080c1be41858b46300c11487c70046047c09381290a0213bc349801f005217a42ca82a7170e15740a581eb258e061458e8e7a8253140427786930bd22e1c63b41278f7e049c08f80230eba0504277848108fe13dc2a78129045a434c3d28a55183614ec73c83d91fbe0c7a116c4f7004613bc2a7811f028211ec23f847d071e199c2c9822d01223d4415c422d828211f463084b5170202542d84129824e1d743be821d023e008c0a0848108fa27544ec8485139a434c13983270cba3ad44d441278eba1df410e8129024e1f044e4421d890211fc89841298f82282a093c11f0282049c86987c1167d049e0a08023023e120423e838d0e361efc3e0911b1402282459f8a0511c2236c29d8563119220ec32e81070c920d7c34f86030da9047e011811f0252049c3e08a08824f047c1f88351004604a44f8875d0efa1ebc4ec81270e8e13bc27b83d9045a08743df854e845b120423d802f1e323c92094c11f07e209cc1968128843b1d1c240847b1e4a39e412287a70c5904a60948127023e0fc41a8875d0efa1ebc3a3847f08fa27244f08739074e446c3df88db107608742b19208843b041c59d835c82531f0408f4127823e0fc4139802314da1f041968a0a823f120423f811f06ae049c3e3831502520874516874d1e02105210ec129062a0f5c08f847b08fe07bc10e8107207628ba10ec023023e049c3e3831507ae04a410e83a7090211ec88d8f2511b6239412288bb10be407c116862d064a1d34515422da236239442f88db117607bc0838f25048a120423d847d203e18b43a689b11d6a199419a82710676244c5c6897101723d7210ec48108f628344fe874d22363c9446d82451176407c3164129862a) (ReplayFast.packedGroup 6 0x3d043cd81c712b10cce23e8481050603e423d802b002e096c332802309ee14049af87d3066e1b14324826701261f4431687310636050400f83330bd23bf40c281e91e8212e490d43338636008c3e882830282007c23e85e91dfa48040f4818484af27fc50785d912d908264ca89a70bb2258a0ebcf4d2081049e280848109ee11f45878fa30d8a4de2049c0f90046050409381d70fa611941eb850109de13dc34c82570e621d3c311864f0d7e0d5c049820914de29c44df8f1b085a46fa104c3d70666299c534820913ad0cce28084f70d7e13bc34c83d7066629dc4ee86a31e4a0b24192433389ee140435f83330d461a2c192433389ee140435f89c51e361a2c1908e6a81273d8c0498332864b13bc27b847d11aa0c921abc4f70a021afc277869908fa29cc53a8a6d14ca07a43b686a30f2a0c9447985371fa507a60f48a7284af13bc2808699090213dc23e8213048a095c155864f0d7e0d747928a7314ea29b453281e906ad0d7627b85010d7e11f44ee89df13b2275c34583578d463a7c25a8cf483af049c07c85010902005c9d581d70e364eb4109429392724a1c4ae41d78046049c3e9846508c2115c1eb80f9028214042778481002e11fc853866503ae2f9c10987310526100405588d0852711fc27790a70a02120427b847d05260e5c32486c5061e235415342938fa21f4c118847d073a2b641338d63064e0ec442b88e1105e0d1c1ab82bd05250d5e25c84b5050e17a472043479e7e07fa193c9a5134e262c4d082098eda1a2c8ce41ff8bd23bb20ebc025003e00a466192ce824f03e4240847b0056005c23e87470f4e18b40f7812706360a949c882730cca4eac92c93a71d65049e01181d70fae03e43a3848108f61e9c31684ef09ee235409341ef890211fc1c7839b0f49049e3d385ed054e13bc54d80ef215a0aac09341d789de13dc3e684650a9e47420abc017003e2a6c2cf8bd6824f104496740f981f21bf427b80f909de4b5a07cc0f9004613bc23d801708fe049c3a4815703ae07bc3eb86f10dfe07445eb8581036a02aa0f7c157024e008c28084ef09ee17b43e48667023e1b1419a80ef0d2e0a9a0ebc1270f9a049c0eb822b077a1f2c333811f067a2eec8e8846e83af2b2c09380230a0213dc3e58667023e0cf436283471542075a0abc12702ae1d7c32e87c90411055e1ab807b02ae03e409387490046120423d847f003e1cbc3b5878306ba07fc3eb8aa10f4a1b9437f80930b02041c0b68efd02de4d1c32885b106de0c4c0f7917714f2358c715847f08fa0c9c09b8592864f1a7446c88e31eee3c0c193815b0f662424356891e83df282c4f089c9167607ba0ffc0f9024e1d2423f847b03fe16021aec1270f92007c09380f908f61d2423f85811dfa0abc14f934702da041c2d1859509020d5c39787830ed601ec0ab80230a02005c27b8029023e1a7c36287cd204e2a843d280931536428c1b781af03d60c3c20e835b86b6282c4ff890f0e6a2c6a1adca7906b6248c4c091871e250d6e39a869d11b2236c7bb883b0f6646244fc835c86af03e4093874908f6005c23f8029069e02a43338095068e1604095822908190d1e1c7847f08fa393a0abc0f9024e1d2423d847f02ae1602104c75f1dd62b2a0ebc2a71ead055e09384ef002e055c0eb87cb0cce197408f833d07761d7c5dd91d108de089c2ef8aa101562f5a0ebc14102ae041c01180f9024e29645308a05084a0eb43b488e311ca3c0c42f8347123a075c3e48595023e28dc34f813d0e0a12d40ad41d794b228141d68a61084a11f452287d70412075c378845105b206121a3c5a302d61f5c19fc6ff03a1055e083802301f2049c52c807b03fe28141d6833b0f9229143b488e31e06055c0b7891c82af08240ab433b94b228141d6807b0cce1f5c04a891d0b2a1da451b824f91c604f4781815a83ff007c0b68127002e00a43e58667023e0254155833d177648448e8812b02bb089c2374127824e008c07c8141090211f40ae87d10faa0d0437886e5054e093c0e8807b03fe166404a86631e5619241cb826700220cec1a3833f226d0d1e4e885d112d10cfe19f89970ba2258a19fc3a30e850cee53a8a6113be35944d34315852a293c78f8984852b0a544ba85cd12e50a562e885d9146507fe0a08023024e05743ea87d1049e0c540a0802302ba1f543e88341024e1bc412781ff08ae2b4a127c47d08ce093a0ffc02302ba1f543e883410dca1bc41538f63077603e4277801703a22a6c23780ab00f61f4432887d5015211ec23f81bb0802160438987310b6234740a3813703fe358c3b188d911c622b47818327052a26d42e88966864f293c493835713090a564228a470ba225ea0aec0230a0213bc27b815d0f9e0a543498667023e0a9c7ab86c4863f1004055415d81f2168c0ae422d934607bc4c5415d8282008c07c85ed0fa61bfc0e886f1024e0c54155815d08fa0c9c562415d8fa61bc437f85ed153613bc00b80ab0fa61bfc2f681d10556300c1618e290c06298452c8a0513aa2cc4212915c824f008c07c8141024e08b43e9815d062a0cfc0e886f10556074403d847d063e0cec30183aa86773a8423e832789663a6a18fcff118060c7a192cea509663a7a18ac017003e02749c481d082bb05742d180f8845b057409383d701f2140427787cf0d260a542d1822c852b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7fc011850109ee1f240f691af0d8a1afc550865309ca007c01485ed0b4e166c77683c1274e0c247ea41ed84ee08bc3e681ff004613bc240847f08fa0adc1cb839907222a843d282010bda166c77681ed0636095c10b8814856f120423e86490f9209dc3e680230a0213bc0158017056e196405582810d2e098c20988e6856f197c3a38fa5082613bc00b80ab05024b3c5d082c7180909de1178351090211fc1ea83d3072a1e92133c277004508be27f92df0052120423f822f0f4a42ea117c4ff0052062c110818f08760e6c0f887c909ee14048d784ff0052062c110826708fa08ba133c4ef002e02ac27f802915361e9c85d426189ca03a20ffc7bd03fe1d743be821d004613bc015801704c2026432c826304ce0adc18d82a717ae03bc8a880ab03ea06ac111821516ea10247728bd10502469c73d42b784ce005c3ae877d043a00ac01182610cb2098c04c81ff09de0adc1538e5117ae03bc8a880ab03562dd42048280856f0264277847d067a3f7c40a8281967627841f589c684c3099c130427789ca2f5a133c75d03fe120423f87a504e60b0c63b42618eba1df410e81ff259e090c12887bd090211f432f8eb51fbe098473d87c106862cec6b18e2f06ba2782130c47d09021ef40ff875d0efa087496782430cbe3ad412887c106860b0c7164243890211ec99d4217841224d41ee89c684130fb41ec8938833711fc23e85ad033608ca0ffc0230a0213bc0ff86590cb61a5a0ffc1ff04120fc415e8272841307fc3ae877d043a09420ffc75d0efa0874130868303fe2a82100c4e5004507fe0178c0c83af3ea466c85d112c1055e5378a0d065e26920a0c141141a0fe44e4414187e60fac4ee40f992660adc49c409392ba1a2c4aa402389de005c00f80f901261bfc01186910cae1bf40ab81d7013a05048038d8483af03e404986ff00461a440ab87470dfa1f24277801717ae02ac80391490b65055e04980f90dfe008c3a38657259e45620a0c09301f2195c5b2402389de13dc46a80930de2008a094c1b31469008e01180f90252055c0eb84ef002e007c54d8eed013a05040ff8431063e2c2a0ffc1d7002e007c04e80230faa167407c8157012602a4240847b0056096c3168df30c961cc410b81ff041210ec3b241ff80f607fc53289db230e09ac1258d4483ff005c00f820108722be413381fe842f2834505898f1392092c7a44141804603e409481571dda075c00b801f013a05dc77e8a9b054e024c277848108f600ac0a080ab04b618b432586e50e620c4c6b181c1042e1f545848243141a263c4e489ad165e20fa121c201131a0adc4c442019a7e07fe194834682af005c01485ed0faa08ac113820082830a9c09481d7012602a407c848108f600ac00b801f04b6106420a864b0dca18b46f98313044e1f3c22b874d05024c4c776412981f2008c0a08025003e00a423e81ff17ce04a41bd8504825303e40ff8be70e9e075c04980a90046007c0ab87d504ee0ffc1da8b0b08de3dc4094415789de005c00f85ed02ae3bb4055809d080a24da0ffc6f10125075e049865701f1024e011850109de005c00f8093064a075c33282430fa61f4434c8231024e02740ff427d925e24ec1978954848714040eb80f90e8e0d7c96781e70cca0c94049802309de007c27b847d11aa09f4362824306e234341ab933f1dd909f627784f711aa0a9c00f827d061e0e0c21983710fae34342f68eec86bf075c9d584ef08f613dc9af8683154209cc01788d5057a3032199c39507162a820ebc1d705620254192809301f2008c23f847d06be0ccc1bb874d07264d0a1afc0f909020d7c23d87470c5a13bc27b88d5028211f41598aa106f731d42598c6885671a0c23c41d786be03e4192809300460504240847b08fa45441bb87470c5a075c3eb85e916fe2a841c0838d0565075e6929151152e2c2c11381d686ef1f4c3e883bb13790d7e192809301f2008c311861f05560aa419983570fae17b40ff435d86ba0fac792435d865a27621abc4ef09ee1f342a782a717ae2dd407743338fa61f444de838b04ed0c9618d827309de1404192869915420e54049879d27560f3c011833d0fae0e241cd80f9028213fc23e9049055e17b49658b7f01a2037480981f117aa24ec49a8959127245dc8e24325863609cc07c8023090211fc23e8357064a0ccc3a78be727561994122872f0ed60d743e983430f063acc34f835f0762442442f8833228a0ddc1bd8a0f13f225421bbc3b1228a0dec99c435f94ea282c4f9917707b61ecc7bc895086bb03e419283330e9e0c6c139848108fe008c1ab93ab0e5e1dac5f382450cca05042808017003e13dc014847d066e1b14324839704ce004404e92f114d629d44e089230d4e23fc03f84b319d50c9e68b9144864b008c07c8357063609cc0a08501090211fc27b83271346269c4d0874f27561994397835d0fa6269419b868b0d8a2624353832486bb1dac4d0831b0f0626341ae87cd066e265c4c4853b11fd0d76214831b090211f41a1898f1d660eb41ed869f24ea112a1abc48108f60cf43e98747054a18b2193c47b0056005c12d89a313164d7c4d283f9064d0cce04980f900461404240847b0056005c27b847d0506096c316866526be1cc43a687d30fa208c419b84690d8a19241cb826706660c6c23f847d0b2616bc0bc807b01aa) (ReplayFast.packedGroup 6 0x1a4a087c10f1206044c49a42b383fe074421b809704fa05f404784450566119c6db810f06f2242a159c231012e008c047850109de09da0ffc097011e08c427780230a02089c13b417d802e00a40be81fe84fb023c118809700461404277822b04ef1a6412b4267945e250c1f489e484af13bc27b88d50565025e11881d1011e13bc27b833d066e075c04b87c708da119446a831b004613bc23e825709ca205212bcfdf011e095c8b682670d16412a133c02909fe06447118b371bd9095e1338a72812f00ac19e831b0046074404784ef002e11f41de809708ca3f7c5528815166a00440b1836d21f2097a118c7c503a1075e28084ef06821a620e8c1d10046152411881d704ae0aca0ffc017005204c40ff8e9884af075c0e8808f0046169c3e78231067a0cdc12b8b8703d2193413382770d1626fa13bc68b14e228ac4908a630eda3dec47b884284cf269451789c317da1cdc25242578046140427b86c51d4e095c272854908fa03a44348e9a84af008c2a4850109ee1b1425885e308fa0354100c8cd0441024e497895512c225744998093118a1a9c36b41d783a2023c28084ef0f9e1a620e8c023011e08040e8809704560cfc3e841d1840212c404784ff002e00a423e87d1068207442338227043e04b40c586f11f6a23340eb825704cd075e113844503ad095e54c8041011e1f4436591910222095c48c426794fa36d20e8c08f04021f441a084e503a109861c38fba841313bc00b831e8403023c2a587d083ff005c0148f9282fb089c096408f811e137c01140f984122684196898e811f023c0ff817d0fae03e401184810056005c23f80a90cb61954100841104be1e941288c168403008c32a865b02fa03e4015801708fe11f43788201042e09dc0da82230356097c86d916b0b263ba41c38a950502094471a4257924e1744482417d84ae1f2c0be425781f2103c113802301320cf41dd8eed066611ba0bec0f9081e089c0be831b2206098419982571541098607c822702fa0c6c159802282fb03e42078227004609cc0be910315420aca0bec50103fe09cc07c82270326023c01184b109de05f434b8aa10bf63d9463a8bff07361d8418a88f9158600dc06180c916d505f6280833709ee07fc36280f9081e089c0478023096213bc240847b08fa05f482780d5102a233413085fb0e8e18b4967900724ca16b42c18267059a33c2133c47d006e1224431886b23260b3474d42618a0213dc19b86c5090211fc23e938f0c920e5c2c98ac3062905f627b81ff066e11a407c8227011e007c0be80c9017a38ac13085ad04ce04fc80381791796041c12182511f963fd44e742679f8228f2130c02301f2064c25885650e9245249538bcb04860944696417d81f2089c130802281f3023c0ff84ff005205f413e87d704ce2ecc19b84652176100c4cc80f884cf05f4011826705671394776427d84ce05f410082778dfe3bb2133c6f102fa023c0ff87d70f4e0ccc12b8aa10ec22ecc8098961129217344a24257870209cc18d846e82fb2ecc0be422f916e49120bec17d00461bc427282178dfe2f5a0bec08f03fe05f453d82670f4e1e8c3eb822b043e085c55087610629085e00b834f04e6177c7a68301042d05f627f80291f8a062a047c02303fe05f411782570f9200a42d380170b4204b47a284ef01561d2c27f808f06e20e241db821d0f06063c893830112c209f44ac893907b630fa047c17d005208bc01185a7002e1684096827709de02ac1a784b109fe120423f84070f4e1e940c782b30bf617b40478f6517610ace015801704be17b41528a9a84ef1d2c1a7848108fe0dd41b983890f49095e0be822f0046005c27780ab0052169c00b85a1025a3d143a5834f0f92282c12b859b13fd095e487813d1276140400b84f7005204b44fe87370222210c2a987e3163623640fa807b112a43dc07880e90b1246bc4348be4845f05f43a580230b4e07fc8a487c90f9a08bc50789fd1416243c504884311b23ddc3bc89e115de1e0c4b6821d0bb21d844ff422f82fa10443a582290f9208bc3d5876b16061f3488b9149069e008c2d381ff09de11f42cd82011dda0c6c40a82770686095c5f38aa3056610fc05c911f06310ace4fc83db12d617644f34277854a349212bc9f922ee120423e938f06863acc34f87b311fa0f6c46e89f313ca210c486422f869e14042778aa10d2e0e2430f92ca84130ca418e89ac83db1c24505417d804611f410087cd0f92169c00b85a10b3605f411485e303fe12c428084ef090200ac23f84f703da194c32c86bf04c61a5c4668eed063609cc10487a5102a0a0457791430442180c6668e471c862f4c8f7422188fa3a84678853f17a63a6a104c50103fe13dc35f8029002e04c423e8b8b19022f7c5ff8c7518d232143668b7c83db11ec01184b1090207b496782090bf61d1c316879d05663e9460b804317fe23e463a4209a59e140427782510d2e3bb471a834320f60a020f6c48108fe1e9c9678243258a09443d28091181905f601185a70f9a05f40f687830b42250c49a893b12061d141048ec11076236c88d895883db05f411784ef002e00a4095879f01560c020bec22f0046005c014827703da02a413985a70256168410b810f17b22f340488abb044205f210bc029002e04ac0548943126a25544818abb02262f620f6c22f0f9a)) (q (ReplayFast.packedGroup 6 0x11ec74440b9817213bc280847b08fe16043a4874d0d26008c747847b08fe16043a4874d170d052e0118b508173008c23d85e91d12008c23d84b719c612dc011847b0bd217b445a81430afa3e943b581070b2a120423f801f09ee3bf40ab8275168a4d1c0b6864f055e22fc34f87b5017215743c0841d177610e43e987a506764a241ad40b9803e00a41c9814b01720c3a0abc4b70a0213dc0ab819b147a24541d9876911b2238c7bb8f0302b604dc09d897321c61dac18b89b3136e29043db8d1c833712dc24d8a65123e0ecc12787688287008c280847b08fe007c27b847d0ec21d7c3898c4f235e025c62f858102862b2c2f48c53096e2dec77e82af18421b440abcbfb1475050e23d847f0e26160404b847d0046313c27784f70b4605bc2a7809996f612dc62940979436008c280847b09ee1d7c3ae91af14322884047c6a318bd01f6011847b18a22aec139402380fa023c04c8022811f008c0cd808f012e1f6403e8653096213bc2808143011e066c34984f708fa178c2a481d1066a2e1c361820080fb066c0a1808f012e120423e80230fb21f4c32f85a71d6a01f45028a5d14b224744cd89b908420c8c39981c504d235fc7a083d707ea0f7c0fe8157042e27b40f2897880fb11f4240819b011e025c3e981430cbe3ad403e873b04423fbc3018687141226fc6008a6c8443066c0a18023011e13bc280869302ae139467841ff8a2e1f7c89a84a082af11f40cd808f028613bc28086931d36066c04780970fb2008c0ff85e3096213bc28081430d263a8428b8bd30a7d01f623e84810336023c04b87d30286197c75a862f00461f642cd85a7096213bc280869308e228344d28a7302ae249451f89c307521d549468735027a108413488d924023d0478b80430c0601f463587e110e2147a10bc19b0286023c82a4215a77e35720f2c78907a1066e01186ff0de2066c0e8c5ed04ad066e04780970dca008c2a5847d119a074437f86f1054e12c436587d50f5a418c12b84e5042e07942a0888b110e22743f68221033606e410a422188fa05341108d971562328a110c221011700dc045422199e633c47a98cd483cb025c01184b103ca066c1108d9a83cb06e40f28e78844313fc014814d0446063c6768de9006e076481f421583ca2b4a0e8c097011e008c2d087d50a961bc427282170dfe095c15386e50cb613bc00b83130156050c0158017042a06ac0dc81b504be3afc60981d116e209446bc81d91ba1050e0a186550045050e0a1808f012e0a34011414389de13dc46a814283ff023c04b80230a921f620a1c08f012e008c3e98fd902861ebc23e87b5119a120423f874f1e021f642f1864d0cb212c428084ef0d32084c12281ff082e08a4272825704420c6c0f48207155e238441782310d16269480c8a668463268480c8a62840f28bc3458a2a83ff1204047809700461f4c23f81430e9e3c040f2850109de1a647ec87af08fa1ed446687d90b4e178c25885fb002e00a473c853f110a21942448037008207fc0968229004613bc23e84e520b6095a0ffc4e51951079604b808f167a27841f989f68287023c01180970fb21f4c2d3864d0cb2120423f83c102863c0430d8fdf087a1e2404780230b36025c7ec850109ee1eec36181e50d02106a0f2c351011e008c2d38097003e00a40a593a708360f5411481b31535050e014808f0046025c3ec85a7002e04c40e8814303ca105473c41e583a2023c04b8023082a023c04b87d90bc6196425885fb1cf607fc4428865259e07920ffc5190a7d07962448edb008236a20e8c097011e2c720a1c08f2079043e12589d6812f025c0a180230f8a0d0408786f10b2e095c10f83148287043c04b808f0a0213bc01187d10286089c93281e50d262e1c0e8825683cb025c011814324ca023c3a68501090200ac00b82130cb2096a0a1c097021e008c2d2808f02861f442778481002e11fc27b802908fa07943a682071e0204ac0ff903d07fa02ac46a84e5102a0c6c5eb41ff8a0212041b3821283cb043c04784ef0046050c3e885010d2607940ff846708ca095a0ffce7b03fe3afc1fe41ff89fe00a47ef818e83cb023c5c341d1867a0cdc9c38e7b1fbe2cd20a1c08f14e6023c0878a4d03a21f140a141d18046025c04785a5124a0ecc3b4808f012e008c2d289250b2e28fc0878a4d11c2238c78181d113ba4994609895d020e081475741d1905e023c01180970b2e28fc2d28925027a0ecc0878a4d03a2257411381e5011e269428084ef0d322fb45728257066e270a0f2c08f021e293404b80230b4a24942cb8a3f027a07444ae82270a0213bc19e827683a30ecc102880e821f025c2d08022812f07443e381d1011e07fc0878097145e28b44a187330ec6236c45d81e513ca0ffc7ef409783a208c404b808f04fa10dc0be81ff021e0d3c133848108fe15a4159895d12b2255455788db0dd622ec4a6874f1e023ca41eb8292856704444918921155e249446d88bb090211fc39e86eb123a07943a78f011219099e01184b10eba023c28084ef08fe13dc23e8dbf1b6a23542728dc119562f4c8b491eb056d043e0ff81d1086e025c13e808f04620acc1eb810f08de0e1c23f847d20f9043e1eb843702fa13fc277875d0a0211fc27b802903ea087c5e8818b1d7e099c0878bdb1b6a23546e086d30da20ade6e28dc71fb6) (q (ReplayFast.packedGroup 6 0x24d44ae89611fc21db43ca411f87ae100420589c713ba1a2c8db40f992fe25544ec81fd1412102c1304099804611ec23e8e0f1c22048425b8a2b12422bb4421407f812a11fc23e8023012e01f40088593072e38ac2ce87610246057c2f680b7090211ec00b801f013a19943338cad1d6a03e423e847b07260e1c09b8023090211fc08f833703361f4c3d288a115060264083812700fe2ce4486407f83fa27f403f898e824f24144b8896300ff01fc57d411f8d3e024c08f897f0656258a08fc093023e24844898927120e2abc217832f11b2243c7bb87cd2306249208fc093072607f408f826114120cac4c7411f81e2008c28084ff090211fc01487a5153a1f4c0be82090f1e06447d2862317e1025623f847d0046025c03e80110b260e5c715859d0ec2048c0af85ed016e11ec00b801f1302248c08f8127013a268c04a807f195a32ec18481f703fa07340788959141632bc0d98260824f248c5368a2d0726008c28084ef08f60cd409081f703fa256450587cd02fa0984205869903d22f3c4ed412180461404277847b08fe38446fe86d30da2385470b8aa10d2607147ac411f812e00442ce8923004638ac4c08a6d08fe11f42c983930ec2048c0af850108f6007c27b80bd1382025408f81fd14161f343e3833d06ee29d43628a9d0d4e3974749411f80fa048c01180970bda004471589810b3a248c27b801f017a025408f89c114da11ec15783211bf9047e011847b08fa03bc19e8a0b03fa03e67078ce11c21025604b807d0022167449180231c5626042f6847b002e007c04e89a300fe32ec0e98c9e8023008c091807d00222d42049c02308f611f46688e57096e3952008c09700221f1c05b85af090211f404a86651d6a024c9c880f903a1024e23e8481002202dc2d780950cca3ad495a816f012e1f1c3df90f90a0213bc34c814106862b4a008c0b70b5e024c04a93ab016e16bc049816f02ee0254008812302be120423f8aa10f4a199c04cca95259e090a049c011016e16bc091815f012e01f4240847f012605c40b1811f01321e943a3809900462a8423e847b0f9a13bc00b8a83160604840558ae0824304841404099804611ec23e8099189d047e28084f7023e46bc091815f012e17b428084f7023e157436290f3060e03ba049c123012e004405b85af02be17b427f812702960e1c1c9813f012622847974093804613fc23d802903160664049414b8246025c2f6815f016e16bc008802b002e05e490783890772199c550825b0485049e240847f0f4a07bc1c481788023048c03e80110295024e49589450bb22582008c7d3016e16bc091815f002e007c04a93ab0cca00443208bbb15f100460b780950046025c2f6848108f611f4759809300223a42049c0230fa611ec18d80d508ca071c1e380928023008c3e981670022025404b85ed024611ec09383d703a23a243688a6d1342075e79389d883a3008c23d8e58833711fc55081d7153e3d620afc07d016e008c23d81d11ece22d205ccf1b137e3c6c4dd89c4812f02dc46f407d816e284450e8737143602e404b81230ec601f446c8fa51eee1dac0af8b5f0f0628844f189b7085226bc66b87b282bf287c50d802308f6057c3458e8e82bf02e404b8a1b024601f47d2876b016e284450e87370ec6236c45d86830f25050e3518e9281732874398876311b63d1c47088a914361cc405b8a11004602e4083856f0e1e050c0af8a1e82871cc40118747142e1a2430340b99436025c05c87150e36008c23d802b002e1d1c550821d142e272c1318bb8817323844548a1f01720f5c0a183f91395050e50f87311436008c3a78a170d0e183c122923f0ccd02e601180b7143e236c398856b142102de011850109de11ec05b8a1b01721cc43a4874d0ea215f450f8a1d0d26285c4e583a70ece1a1c47088db1b7a22a445d860f0c0e0d643858794817302dc50d812300fa050c05c8fa4824713bc27b92d68173048c05b8a1b0286008c23d847f09ee1c9c3b580b90b2a17b42f485a3143a284c70985811d12244408381e5143e1ccc7c48b1b11b6018445d87930d9a1b4c4118e91033639620f2c023090211ec23f87cd0f4a27ec5918e6e81731c9c09180b71436050c011850109de11ec27b854f1d1202e455090d31d1e1b343698e911cb204d40cdc8bf0612364205cc02308f6066c74886d10d9a396405c8e8e8247008c23d847d1d0502e60eb87d8816f008c23e847b1d0613bc27b80b90b46153c011847b040202dc45a8b6503a102de333874d0cca13bc27b85a30a9e11f40a1848108f611fc7d281e5195a3acc1cb83850722419c05b816f0b0102de1158fa509fe120423f801f09ee00a40bc8123042e02f405b8365031e16fc78087d0842f2ecc074420189de13dc05c85a30a9e02540a541e5890211fc27b87b5033622fc3d28b0f0fad0576011847b19ca12dc74540b989de13dc05c854f02ba052a0e8c02308f611f415c8c5082bb13bc27b80b90a9e008c240847b002e007c04e91b31ee20ac415781e502ba18b43418b6103a2158a0aec14308fe11f408f82010b26005c014838f072607bc86990db214605743eb420188fe11f40cd8d031f49079627780230a0211ec3a4874d0d262e1c74741d1828615f400f84ef090211ec23f9347214e18b20e2c50109ee1ed432786be83371ed47da41578046) (ReplayFast.packedGroup 6 0x18bc011848108f611fc047865f0126316c62e87a51cf60b1471f82a52481024e04c82cd0592024a04cc2c30056005c9668263054a04548f440938046120423d847f180e38c460487a4811f007c0148011004611ec01580170152196c74787bd0f961bfc12f808f013207b4194809314090266011848108f611fc6108e270f4a0b7c728409380461cd4126891b0bde2294306408f803e008c4cd89a3134e263c39a85ef075a10943b388e111ca22a442f860d05be0b5422540298a0213bc96c401f803e023c014861f00fe008c3d3879d00221954280847b08fe13dc0498f5907e20e248d78c5f18124a2412590cf0d46277a014c0110a0213bc012c6550d31007e047826b0506004401184ef08f600ac00b8025003e00a423e807d012e02649678623022603e491e8115023e2a8c091850502421eb47428e931b7a1484093840b08ca02da093c0110962008c23d87d9082e178c2a4819304523a2c3fd8e151a9e42ac0d98de28247120423f8f0107fe1f4a090c24507620b0c193411f804613bc23d80171fb23174205846501561be208ac02309de120423d801708fe1e942088c5d01560b3c5d141138226023c14180990c46025c03e862f00461404240847b08fe13dc536832b022a0fc435f8a750d46317c3d28e72822b29b414180110046120423d802b08fe07a45398e7b1cb648f42328dbd0fb21f4c50585a70bda3c044918e15029e2bd2089c099011e0a0c04b807d0022008c23d83d701f229b4195811316a607a462e8e5b15460cdc74986a51381044e03e83d701f229b40478283012e18bc011850108f613dc1f886bf14ea1a8c1668e9281f3023c1418099259e091413583b11a2e01f400884b1004611ec1478ae506362d0c1958e71137e28245ba84331d31026603e808f090211ec1218b050c5a2f9c398809907ae05045488b348133044c07c80988227008c23d81e923f6276a07ccf2710ae0a444ee409983ae29b204bc48108f6005c38d93ad0c59023e00885010902005c047809700fa026438d82130cb24eb204cc0110cb2023c04b8011090211ec4d089a513461a2c04c8e7b01f218b45f3874d131608b44c9919d022604543b98907125e26342d384010fb103e64d08097134a1a2c04c8e7b004611ec62e801109de005c9678aa30f5e3a4c3b586a503e626244c78337081602de05588368133008c23d89a1012e26943458c5d0022120423f83f907ce262c4c6874f17ce3c045518143134d025e317801100461404240847b002e11fc27b8655048619649d689a107e21afc4d386a318be3a4c3d28095859a39ca047c01100fa196428084ef0d3201fc00b808f275a024a047c9a10c5e008c280847b09ee0fc455086bf011e269a049c02308f60b14603407f80461e9c23d8c3718722a8203ec6550023004437e81570a6e01fc0118b5100fa17940088c25142901fe008807d0dfa11f401186e5119a11ec3788e8f0dfe01fc7408e551d0e17948cd88831d92489c6c780bf16ad01fe008807d0dfa055c00886cb246e220c76490c300221b2c011847b0de23a3c91b88850fe61bfc011847b003e025404982e11eea01fc71393471b610256011847b017e3642049c02308f6353203fc2d31eea008c23d801f1c7a4d1c6dd407d80fa004437e815680fb01f42f6807d0022008c23d86f11d1e01fc011847b0dca3a4203fc69f00221b2c01184ff08f600a4335807f0dfe39640498de1204606440c590630446089c82090db0fa9024e23e847b00463a0c28c853708e216ec992887911061ffc2a08fa716a2031c6c8407f843238ac813407d88f6008c7094011804611ec00b847f003e13dc23e80b700fa025c09185ed02be00443b0859d0b2638ac09b809500fe02f407c809319762d2404e80d50131024e03e81230046025c2f6801109ee38ac00f807f017a02dc2ce8095012603e446c875508fe11f42c9813708f631546718d911692074c06a890512ce39641d982ed05de3c5a07cc023169501fe03e802302462d2c05b807d012e00442ce80950126238443a8023097a01fc25f4093955e1da41d9891280ff02dc03e81230046025c2f6815f00221d842ce847f08fa164c09b809500fe0cd404c8e2b08f603e44908913120a1cdc55788d911b623947bb88bb10be047c48783ad03f2240c0908127027e06bc1968093017e376209fc33501e2008c23d801f1ee22d52093c029002e04c4011850109de120423d847f0f4a06ec1b386991729048648281f912060cb4211847b0126112c0e983d71afa02fc0e3411f8f9a1f1c1308925124e0f5c3b6842f0f2a1b343d940f9816e01f409180970bda057c00887610b3a11fc23e8593026e025403f8335013238ac1d9876911b6238c45d8f0302b603e44b881fd13fa1f343e38261040e28bc51883d70eda46e207cc10700fa025401183b30ed2236c45d80b70246025c2f6815f00221d842ce847f08fa164c09b807f066a0264715850109de11ec39b8111022603e408f812112da25a4758869717c225e2090c097004617b423f847d00fa00442c9807f066a02541d9876911b622ec71580b70246057c3b0859d026e026407c811f11c222a446c8f77070e1404277848108f6007c0fe89c91d621a5c50286890c0e396c0ae860b0e16197436881d51ee20b443ca8eb50f663c7453b411f8f9a1f1c13083d7023e)))) (q (q (ReplayFast.packedGroup 6 0x14dc08981d101d1052610482cf03d10046008814884af0044873425180221dfa127c01121dd090e0088508805b004401641e98412088408a824303d2136c846824b8582380a0f4c1e920e20b4c6fd4243858232da118c4dd0c4a4cba116c4db211908ae2748fe48453019c28b87ff10da221476e42219c260824259822107ee075a111d09d10c508860a58208843f187c1e6421d8556187c36e92b484330aac10bc61f23b5084e4328e8c8413074468f41ef8da207ba103cf73118107b628e81ec83a304540e880d51981080625981f883fb3b2443591230baa479a0fcd11922823f320f7c2f322cd074670081d10586388a0e8c1d10a6e03bc0f7907103f2386470984b316ee12cc36e922309ca37e402184890bf623bc400886f202e46620f7c1d10a6e03bc83881ee83f307446ba41f78a2e07ce8e588ee83df074470e8e191c2635d471281ed9f4e450459541e9a0e2380a0f2ce01057a37e20ebc1151981074608a80bf19810716764886b03a2448a0a0c75f26e504de5bb9280822b04541648140822b388c0e281371926045209bc137038a050470c81d7006a01ec29b80e90dea018425b83090a6a2034894862f253a21b443888650fde021414183430f821a542fd84891c25075e0e2811580f614dc0748137022a38920eac035110a220c44388650fda1224243808504922f8a0e8c5cf232507160e2906f1c45071670c8137028207147118035096e145482b85fb1c2612240618b771ae9071670c81370282384c29b8e2510d235d425b81c5200620020e2ce2510d244646ba4141828237e4998813682fb0244091415990e609b425b9245154e0ebc5944141828205640be419b8a2e12dc23a88d710e64af48c89245110a17bc30088d3205a22bc2aa85b9119d05f65f98e2282b337e40a081371c3201ec29b81591c4a21a4074415981d2043e087921c8283384c01b8e19026e05f40ac86cb1bf2013c25b8537038a1a7c43486cd1aee05040cd41c59c3204dc0be8df91c4a030c71180370636145c25b8bf917fa35d4337811b23de0a940618d75006e013c03084b708ea2ddc80a8489090e373c2fd88910aca097c99187e9046a18bc558929d029a21b426b800d0216369a0cdc2a504be197c19c938882b337e418d82a51c2612dc28b88d7110621ac8c988870fda21cc027806108ea00dc95e9191156249142fd83af027a09ac12f828f046a20c47818be302b1066628b84b7257a464496d8873248a17bc3a0888704d61fb441583af156105f609b8df902ef013c28a86f520920a9491188aa82e32f8c0b3c67310f905860308517096e11d446b9245257a221414185fb221d057695e9299232104de09b815c82bf046c46b415d9c460b0c700415b90d636ac94e4137826e347c0a5c2c11c01050e1428892826f41bc09b8e19028619e436e814a82af1b7433c8535159e1b0c18586bb24ae16b20a5c035048a145c25b807b1c26380476987eb0fd21fb4432886b110e1224243929d23261f7c2fd8565112218bc2c185e31aea14d499185ad0d8609c492b4143a44637e209bd06f026d05062fd813f89122d1c4314137826e386209dc25f03ce0ce432f41378a2e12dc7098e251c022cac36888851116220c82c889d10d619d41758b0c824f0d641ba8ab28247004402890310a26027c18485350a12144c02884d921d63ae43c386c8823f1e74839411d8b6601fc2d8411b80b6147444188871d921fb405880af235a42d417b82f502763b3a08ac53710d23862089c0c926023312087c5350dba19e418482a5258502e635e9362813306a451240978726164a04ac34b069a1f6a049c42b0276114a047c0a30b863eca03fc74d1f79012e0b0924922f6012c3278599227101f601b848c805719ac367899e80070474001811a805345049134025802209e413f802c804712dc768401f9c02065c6ed4017898a47ca008c0110a0213bc00b80250052005c00f807f0056281c011834f06a2275c1ec89ee8047007c0158023148e005c3d18aa116be1d8453485cd1471008e00b80230d06004423d854916c23164550402b802e1a0c03e4029802e1a0c015802900fb1d7c049402980561f0400b87cb0d0601f419b80b90052023c550407d80561f0400f8a69002e1e9c3e6868300fa024e0148aa080fb1d84881821f052900ae08f80178126004432d802308f63a3c015801700fa0262049c01f0022025432c865314c629443448092812b007c00880230a0213bc23d802b002e13dc093864d012e298c4ce810f0d16299c1f882430d7e096c08a809502460cdc0894123824e025c00f80110c9a298c4ce810f0d16299c01580170486096c08a83f114d21d1c1958a65140e048c2d08a29187e0f6c58189ee812b140427b86bf004611ec05c8094821f00443268a63065612c4011847b08fa31747428e5b021e2a8c7498af71b2649348cc410f804611ec5f3810f1c7d049e0938b870125049e00b802b04be4b14011848108f611fc0938c5b1c7e1e941628e7a824f005c015809882470d3c8d287d88053008c277847b09ee23545b04025804a00a2090c1330b4a04aa08fc6f12079044e46a8e5c81f300c4428408f8046140423d84f7235e317a00fc0110056005c00f8029011e024c5c3865b0133097c04c40b785be261a04cc02305922fba049c02308f63a3a047c01f0052) (ReplayFast.packedGroup 6 0x5dc0968cfd02fa357c31281f9096e32641559383158d05f667e8d5f04023532096c11321e204b413b817d04020a1616180d51cb105f6100817d19c509de03382951d2104b66c88d9f025a0b0c142412d89663f3444387ed11062214432866b08ea328c0968061244247542b2814d09ae4c946b54177838200b40bb8277062b35b46ae4277805a07040bb8d5d005a07040bb861f1abe33f46a681ed1a721bd4152827724f60a6614c823f0c924eea13bc53701d105de878811302ee0ac46ce4177809e044c29b90af02ee187c06a819305560a6412f8faf047e192413b83151b22019c2f2906d0d8d0c5625988210a2e11d46c08b2b0cea220c9928d6b057e06cc6c442f59b6a07b46b342779b3e3a4473488ef1d92220c96d86cb1ff105de0bb80ee838300b40e085371abe21a469c82c31aba187c15f83cd1a85071e01b84b70a2e4914135815c838343c40e08683022614dc0e386cd10d20bd491b88851116220c44e886b04ee0ace05f8ce284ef3964366851708ea12dc8c9822185d6174c81641c7848a14dc74885e5017e0a9c3ef8cf30636221444181c7110d070618a8113038243c429b88690a2e11d413b90af017e338c1108cd50cea12cc2f2853d0b7632cc15f81b319b90706878853710d2091413b90af0c3e0acc18b81c1036617940ff8319857e39ba0e0c3cd03810c5e52181af06320c5a159c2b31cb10c662f281ff089239ba13bc2771d1d0c5e1598de0862b091408985e5017e33cc0ff90f11d21071e432886b0fda071a189c0c919e50c2e28a85131d1d0c0674886d11cb109de0568277054d0bde2dd9278856717940ff427d83da19ac28b86cd09663f34445889d26a20b2401b92a504f904fe01a8b788087010c259813f05650bd643482a68567145c2598043257907fe03084b70a2e00dc3ef81ff0d562214441814f10ca21ac91084891e46127a08ac6d31a7900b601681151a5a0b2415942ef82de03f40d88f8c856f206c87a42b3805a357408ac11505660b2415b42b98bca1b1a15bc2c301aa38b2159ce4b057a035473342b180ce3a3c14ac4b310450a4e16180bf050b03546c0424f861205020f4c0fd2102093a08ac113022a07a41424291829e2fda0f4c1e915c50a160338271199905f625b81f8822b0454089817d050a0b2404885371902367413b81231d1d0a16089828504110a3624b918f20390a1625b849d00c212dc85980231b6a449472c4281896e465a0bec537199a38f460b8d7b1c960a04434817d1c990a062898e2d0da62df486b8dac84ff19dc43c41c78966018401b86ab253a02147778488822b044c08a84b31042071a13ec0671f9a1b3444191671d92056489141c78226071c13e86e90966465c442886525022f4c678427d8a6e0b2413bcea710d236720e3c4b3022614dc6668d7b10d239343748ad4822b12cc08a869f038e09da13cc02311221fa213bc537054e12cc6668e2d1af6392c13ac037045f1b4c11741158a6e0a9c08a84b3038f20840b8c537054e367416a8d80824f004c896402d805a044c09380d5019234b467e86f520e2019c6a684b3008609dc6af84b3019233f403382af0a2e14dc27281c725b605c44318e36838f2214441886510d612245e084a082e321a45a38cfc824f00b4089809102e234b45d88c99096e018413a82771a9a136428890d7091e4c243cd81c71a1215e40938d4284ef09dc4118cfc84ef203431785e503fd09d664c85371abe21a40f48cfc84e312dc4114267806e23e20b8c11302e2030c8378ce31b2207a625b8061104505c608980c309661bd48cb811311063b248618bd3194504b665190cd1acd04567268e2d03da35ea016c02d025a41c408a412d805a14dc078906f022b3964034c2bd1c7900b60898069022a04b469684b3005a208467e402d8966465c02186dd09662214441886510fe122424385fb0c0a17fc01681491a1213943cd81c71a860d64559923f256905262fd83cc805b15940508bab175e145c23a8107005a34442de931b10f104b60b884b3017e20846bd411580d2044c09684b3093a0452096c113025a05240b8c4b3232e010c28a84b3110a219424485fb20a50526259849d029104b60898171025a33520b8c1710966465c52188870fda0b440f44171999a04b636e90a480d305c4138804304cd00b60348d0d053e13940b6816f008e03f4098812d005a06c44ab836e84e305c4133827104ea0af469c42758966044c15e8d1309ca30b428a809104ea1b2c95a865d053e192439490a684eb4b6c4418ec9017e44646c04271822605c46af84b3017e20846cf42679a5a393471681ed017e35ea0b8c171006e010c0208cc7194e323452182bf199105c6089817126ee088667986d119a9075e69c86d11abd05c625992db110e1fb408a81711486052410480611da642cc6da417183ae05c4104c2bd19a905c62598517257a17fc96d88870fda220c43591910e8211d40308ed3248a464c6158c271cd209240b841e99ca23b4c66e41d79c5a0afc71a4149999a36b40a78ab0822b34e46968ed31931044e70c814902261ba411081d709ba0abc0f4822103ae0454104426389ba07a6312866683a31ba43334115a0e24da2089c2210226052415792d30442044c838936903a2052408982af044204549698d14822b0884089907103a249fa089c149022a)) (q (ReplayFast.packedGroup 6 0x29424c8023025a12dc069927c827f17ec99e4137a4ba409a021d0f10047029424c812d01b2029424c812d0182010c0be8043014a126409680c11b0204dc09f80231b3a1fb444391eb1b3e2edc0adc2bf1b1104de02180a5093235ec060812c8087029424c812d01b2010c0ad813702ae06ac4af4137826e39620adc2c30087055c0d5895f033605c40ad8e691cb238b4021803701f636d4033851708ea07542a08b470fd20934042415b82b6066e0cd817100ce034c0f78cf282e305c40dc906f1ccd06e60b8906f264105c60dc815b0372019c07d851708ea39647168db503aa2ddc29f922102e209d20adc06904de050c033847502b506e60dc81f381a641bc67841b9837214540698cf08373034c66a851703e6034c6788bb703ee004c365815701a6338c6788679037201040d591650d2e42ec2fd84f9044612220fbc157035602aa0dcc0fb195505c6448810b0fd22ac20b4cb8f056e1ffa0adc1d502b5055e0528499025a034c06c817102ae05a46ed8cb3027e43c46eb416982e2055c164816921e238b20b4c51708ea05a20b8c0d902ae05c48378dec82e3055c0b880f5037233c47338033163e43c472541b9a0de055a0dac2c51ca105c602880fb1b6a37140b082bf1b6d055e0528499025a034c0ab8ce302e203640ab871682e3055c74780d902ae03ec6dd80331bc203d472c8b1f1c7a03046c881f724460c020b0c1b9146900fe01f911482af029424c812d01b205c40ab81610586376a0b0c6830a6e0a9c02780fb036a359c6c0804101ea1b4c069816101fd06d610382c301a606d466a420781f60b0c6da41818592375a0b8c15701b21a0c29b82a7030205c46bd4181858604de09b8e2c82af03640ab82450a6e060410382a71cce050c6ce420782ae060410380c104ee376c6b581ed244637ba13bc037009e03d40b081b51b021b449118d9e840f03ec6e280c105ea488c6e3415781b2081c01b806100f6145c13b8ddb1bda375c76982870fd61fa43f6924510ca3b2443588870da2488424484a1093e1f7c6f785650bf64edc31785830bc6055c6b54277840e09dc1378279018235ea13cc2790182360213cc0f5006e2c7a13bc1b504dd09d601b806108ea445486241b581ea00dc0da8b7703b248840888ad684df00dc030807b01f6145c6e28dad1b6a3b4c14387eb0fd21fb4922886510d6221c36892210912128424f87df1b8e22442b285fb0c5e160c2f181571acd081e06c8180836b019c103419d81aa32aa0c0c1810337034c66a4181818205f40f68181196605cc47788011d9221bc44191e70fbe160c9a0418180ce03ec0ec88c10b761ffc40d80d319e232ac67980f5176e06040ce8cdc82d31b4c17b8540828700dc4a988ef244212244008ec90e821fb44378883028646b20adc2790fbd041e16a82d11cf503fe98b8cd481f7029424c812d01a6029424c812d01b203ec0cd84b3096e056c0b440fb809a029424c812d036a28d4083827500ce066c0528499025a06d40268cf11cce254c4b292210fbe159444885e30fd247547d6814d01fe03ea0b4d12519c9041e13a819b014a1264096830b04ee041c86b8200820f029424c812d020e066c01781690fd2488c18590d71cb2008c71e4169836a1b7433c80ad1d9221ac8918ecd233207241738b630c5e18745df86c10efa1d74146865f16d21ee43e087bf04de05a213bc19b0616435c7474275814a126409680c10336029424c812d036a013451a8d9c8337029424c812d01a6029424c812d01b2041c892804d014a1264096819b03f60b0c72c8cd50cde019c23a8b77202a48846ed816b1ff907ee25984b719c5041e0528499025a034c0fd810702b633c20fdc27503f60b0c7344275814a1264138c0d9025907ee0839125014a126409681fb096608060698ce283f707e4060817d81a6328a083c0a5093204b406c8106827b0b246bd4107a24a05f40ad8537020e04f41538e90827b05f489281070279056601b8061096e145c2a0916702b2220c448915e827b12dc7348d9f04ea3a42083c0a5093204b406080a5093204b40fa8107096e145c7e6888310d6464c44387ed110a219436682011b02364401b848709124a7c922874123fa04f414581fa840312dc7e688831d9240a413e8e5882fb056c0528499025a05f4060820084c747b473d4201814a1264096820101b2399a100c4b723d6220c7648fa71b3905f6753815b809a029424c812d036a28d2096c02d025a05f4089815b19fa080464c82ab04e21ba441084b304c509c629b80ec84c7098c6a64201805a04b40be815b19fa019c138811282b700b4096817d0a6e056c06482ab043a0a9c6a686252399056e016812d02fa145c0898091193212dc1008277050235348a98625054a1ba40ad888285031ba48528c9884ef1a0c64c85371a721b4c1538b7d1a9a4e5c6844201993208041408c988403357436e867900c214d4050867f1762220c443886b0fda4a7448b862f1a121afc5e98d4d1c0a42642bb857f2069070635e87d282fb044c0be81c121e2208425984b7050a338a0e0d0f1038212cc25b82b31b2107060be81130526066c37480c31b222b54651419b8d3e1c5c3418537054e2f1c5e18ca31b0200dc369819a82fb044c0be90f124460ac20bec17d244636720bed0f12446413c7474177854e3a3a096c02d0382) (q (ReplayFast.packedGroup 6 0x187c15592b1001a04e484f4039893200b407d869f033604b4006849903a2069c0d08039022600bc01682ab0c3e04e47288c2d211e4a6c09b41d196020032096c0fb0d3e04b424c802d03370a8c024861f0dea0a6412f412d805a08b401682ab033604b46e4419b801a12cc6e1830d1ec904d60d08dc481f704d407d8ea7033604d401681c58546189426e81d08337003409a80c901f6066640b8e8e82ef019c863415d8342371a09ac177026a05747534177826a08c4016415f86ca455c96a415d845a00b20abc1a51cf904de155804909ca05cc7b8919f00da117c1b08b20826b04dc7478137026904e6160800c826b04d47484137826e399c006803d096600b4122815702ba0c8476687ff10ca3a342fd813882af14dc09b80428273003401e84b3005a0aac122815d0d960c84766880110de4ef209bc219005904d610e802c825b087c01640fba57200b2063c61f0059003624c800d03ea04b204ec5b904fd003601180fb013a12dc006851708ea08a4063902c8217033408940c7818e47940fe8882818f172c2e3810a801b008c6ae802d018e003433c809d0272091418d803703321b2c25981370932044c5bb84890bf6417c7df81350fd246b4141846d0d760d0a09cc157018e003401680232172353209bc02301f7126408980c7019a33f2063c00d0d3e008c063809d096e03ec69c8d4d022b00dc117907881f7008c063809d001a00b402b867f1ada189426c88fb21b2124c2b9857925f612dc0168245004630a45ce8b9717363414397803302be13cc27686cb0f6a04d204ec499022600b40118c9900920aac0b984e5013a01ac2728173026e3912063c02319fa03ec34180230a6e0a9c6a680fb018e003401680230c4a136486c8d391a121b4c019933d248903ee0068499022600b40118537062a03ec36e8d3915920afc6a140fb83aa353a063c4990226008c0638cfc801b008c6af800d022a2bdc0ab86cd0932044c06f80fb004609d467e4115801a12640898023022a12cc6a68115096e12c407d802d0c4a015c24a849902e615cc7b8806b1e09045608a8023027205dc0fc8cf882ef3f344418ec900463e9c67e4139804633fc0338d3b03de33fa08ac023022a12dc063c0c71931045606380231a72008c0ab811508ea145c64c8fcd110621ac8c9888b113a0884442400d8046357c01681390d061264089824508ea066c0eb84b700c2071418d81db010605dc01b929f033202141d78b4710c6220c910848923ca1d04862823b0019076e09c824c838b1264089813903ae018425b8023038a09320ebc02303360804011802d0c3e145c29b849903ae12cc64b8c3319f634cc15586d11dae201444e822a83af008c1268067038b07bc69c419b9ada00b209cc0231abe126408980cd02721a0c0cd802303ae00dc25b802d048a008c28b88d710e606649229191257a222c4418bab175e18c4319828b0e82227443586092326228c2c385850fce3c5c33882f0833700b46b681768273126408980c70046033464786f115920afc648410b9bbe448a04ac6df2429024e1898d9e805b008c0fd802d1a59020e25b87e90fda2d1c9b3402d844612640fd802d03ea09c4041803500c212dc28b847516ee12240498ec910d602540e28ecd2246487c8c987df03ba076c3ac826d0baa221444388790fda1aa4042863505120dfa049c4b7006a2ddc24492210e82018423a87e911064a7c04287df05120924862800d801a04e408585571021020e1388223033612640fd802d004609bc6a686f509b200d403084b7063609cc0118517012614fc0e28bb10fd211b486f933f010602143be814d050641048749382812700d403084b703ea0c6c28b84751106221c764886b012a07143f68ecd2246487c905808508da17b40498b4c84eb12dc28b847510e6235c4418ec910d63b3489191930d52173c2ea853c84e312640fd802d03360334126426f8592055a126c02319f9088e0cd849903f600b4011820181be32620fdc19b0636145c29b81fb09660b3c01e810d058e08040308199040e3c541118363156a07fc4328205204a3a3436b91d5118e1fa442a886b1d7a487a111c2c703f6066c18d82cf04021264089803d0332307416586cb159238d2103c4b30a2e1fc43fa886b0fda219c90f8fdd253e4094746826b075e17bc3a0882a84030b1c0cd81fb09664dc408641fba732066c163831b04e60b3c60b90471c9507de236906883e70f3472841d5854e33fa0aec4b30a2e4b6c4418ec910d63b348cc82ed02b906e658b8db48337008c213417d8f3a1f4a0bbc0231a9905c62f2811282b31c1c397415780463572057c0af1ccd050e44387ed06563e5207fd24311ae220c18e91a281f7008c64c40af85c238b2021c1771b39008e01180a50932034c0964023815e010c0ab8023048a029424c812d0356030406c90af1b3a399c67890f102863a3a057c023014a126409680d309623e6c0fd4043814a126413880a5093204b4341853700860a9c07d8517015e36046b386d3008215048c88883110e159443587ed01a6411407f40af81a6010c01182070082145c0338683048a11d407f82c3184e30ac0ac86cb17a614fc5bb84890d0a431443c85cb0b8e377c05740438e2e008c7cd84b10085008e0b8802309661264052812d096e08020b8c023014a126409684b703e6) (ReplayFast.packedGroup 6 0xa6c9aa420780de133c78541cd822235cc0e68d68840b04240ff42018bca38020dfc1bf08024d820ffd0c922420e720fec013263104be2be812e83f71d84977417d82fa41cc3e941f98fb21ed483941e78e923bd20edc343061203a20dcc6e3060e1ee489441618bca33020afc257152a1a5209cc15f027205820a1cf0f083504e609c85310c7e1b7433c8f3b235e06e436e85310cf218fc79d8143071a3dfa0dcc31b04e6069a0afc15f01f606e472141d78f1a0f3a0a1c1d70286079a0ebc09f0a2a3fcc03981db03ad07be3d4872e82bf06e40af80fb19ce06e407d81ef057a397a0f7c0fb037204e428a90570bf6324c74184b904ce036408941e7813e14547f985310cf2402c36e81e68287027c28a8ff30b82170c29886790dba46bc7ac814283b7027c28a8ff30b82170c97a86dd1eb2458a0e3c077005906e636e81db038e06e409c809f0a2a3fcc29886792016079e31f81d704f600b20edc139013e14547f981c700e6075e298863f159e12bc3c385c4838f1b742988679235e04e404f85151fe617042e18683005e3d6434b414395a2050c3d19084828714c432285f9048200b209cc1430272391a0a1c14324ce1b7429886790c7e3cec80581c7058e04e45d486dd0a6219e40ed41c7861e01dc889413982be04e4666813901f6390c6968031038e35ec0eb8e2d201640041738e3d0b9212e44008ec90fda220c8d6832b2375075e07d8e430d1e400471e41c7827203ec9338e428273057c09c81d7038e2e2c2988683005e19e436e863f1e76079c258864723560e7425d82ad03d9079e8008ce303ce07b61698cd483cf451c08641c783ae04e40e381e705a606e40f741e7a0160b9c44c41c7827207b40eb813903ce071c1698d8083df400472c41eda4ce40046c841e7a28e1a3a0f0c4b126b1077602c911283b746bc81041d78272057c64c8035038e33f402d900b0dba40041738d4d23a612e43ff880110ca1fb4244909b2359071e93381388383162c7ac41b98a6219e437191af0d0600bc806863f099a06e20d3d11300ea069a0dcc3072356069e75584ba82bf43f40af416181f63a520afc0fb1c86057c5db815f01aa05820b8cec905d246f20afc15f01f6390a0afc15f01f605c20afc15f055e1b7423287a71ff207049c3415f81f6057a0b8c2c7057a34d2022c0450251058616282bd1ca1057e0af8d29059638ca0afc2c72179050e07d8e43027303ec1638d52826f15642c041158b86303a087c5fb091503ee09b80fb021e030c08a4137821e2edc649800d02863a2408781391526003409b84b5006e387c1488dc0826f03ec08780d5026d04e60068e79021e145407d90570bf6035409c87ff103621940af8bb5026d057e24c84b5197a4c9c6584143821e036407d4137801a33b2087c00d1ab203ec0a1810f217204dc10e80e8826f003406f8136828700346ac800d278904e60889122826f3a2498a810c822b00346cd411183a6349a04cc1e1013103ee07d800d0582398a07fc2ab03cd03ee0068e631ab2488c07cc2bd1c8d031e52990ae81370584077402d9fa21b0a011c2bf1cc5003600682cf005a008c312809b02724adc733403b814603f418d803b00ae0d9c0af93450c32462a04dc02d1ada008a041c2c1213d01861528d06807317ec5b64023801a03ec01c80231f9203ec01c8023001a00b4030921d05961e9c737406181f600e401184b700ce003428b85371cb203fc0a186cb0a7e117456481c68047008c0f68060804700340568023102e12dc01682451856399c6138ddd0136084a030c4b70229008e25b80ad001a04340068b25032612dc033802d018e008c0308053027239a45de808310ca3f747d68283211d0186011800d187a1a0c03080c7164a03e46da81a703e503e60068b25006212dc0f68b271b8e044455b4023801a30f43418061018e1b2c5928193096e019c01680230cf204dc029905f01f2427414187e910c608e209bc171164a04dc12941718cf21b2c25b832b20be03e209bc6790d962c940c984b720be458c34a80f905060a8419581b8807303ec0568039001a338c40b800d0072042e1608cd481f704dc0858d91019a03ea09bc10b001a3f24085853701f636444348e91021e00b2085c0fb0966003409b810d0932042c18d84b3001a0b3c0b89197005a091444387ed03fe081494f4171801a00b412282071e2904de25980fb001a00e40168499194604dc44287f310ca3c548128e8d03260b2c2b285fb19ba2afc9d1810a826f1f7c066817081f7003409b80fb1cb2071e16b8e6e81f7003416781c701f604dc29b8043001a126461e80610d96031c09c8e511b02069c0d2819f1b6a044c6ed91632105071e09b81c681f7003429b81d70d0603ea0ebc13703ae071e006803919aa0b5c66e4137801a071c0cc8137038f00b429b821f0085059e0b58f9c80c30184006803d096600b4122851708ea15048c892c110e6220c68587410eb2071c2f7886b02ce48120ebc00d1e2a1fd43f68dc3096600b412280611f2a0cac10341d586ce06dc8d441d182e616c20cdc0250c9100e601c82cf001904de3418137001905c624c817083330b6c72c41378a6e03ee15382db1b0100e607d802d05464b4c01c412d8ae6124201cc00d007203ec064819881f700e409c8e66807300b407d82a3246600e207dc039005a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e637f84630bda40ac0fb936b027102f604082830dd214d41848141017a003c81886c30c76006c26c88bf271241448a58feb0612050429a80bd0036003c2488495206213c431086131f2e4ebc0c581bf0c9e0d0a09cc79f02724a6c2788284823b17b4376846d26d6136499f87b90f6a099c309811d02ca453c75586412065099e376846d267e1ed43dc84d90bda4dac9ce865d02ca18ec1334285802643aa082c53109820424374863f020a3cec0d342818d96074213ed0210225095e29884cd049b04249ac41c1838247ca120c6f5099a4222103c305040d089e15286e90975081e90e86f50c3e0a9471c4173850e4eba09dc6f1027503e637280b681a7003411940af8ca2195c7c784ed1ff5025e0698227012e34e40b980f9012e02bc0248285051502be04b80ae81f3025c69b8097059e399204bc0d301f2025c10381730de200346a9806f1aba3dc45444207812e1bc407c800d15160124155820704670b6c74d42319f3e39ec16d8d4081f3034c07c82278de2025a07cc5ed02e6089c6ad82d51a56012414280f8844f05cc118806f1ee2089a118c5ed01f2089e12682d31c9104de0068d96825f0da40974097816e41c404b84cf00de05cc05b802d0bda2b2c8138241208208ac7b8858b026e4ec40b6857d04620d541c5822720cd08c614f8d1d1f16095c7ac9092844f011c11390a2812f02dc0168097026f17b40b984e5208204dc38a8749045309ec5f540978bda05cc0168229044e1394813904120ce156404b4229808e17b40b9802d09ca03e4820822b046609f42be846b06de3d3a05bc0291cce02dc146822900520a64006807f1cbd02de14c80b701de00a40068e5f016e0804146822900a2144c87882930d9a08c2114c0291cb200a405b8e631c020a9c11482398bca36041508cd484530a9c01480b7055a398c70085e51b02074c58a8292816f0a3401482291cc609cc14584c1238215cc75c8c2d21e208e405b8e2c823730ac613811b1b0108a615480291cb20ab47318519054e3e0466a8d81045200dc3668fcd03ae464444385fb0aca0a02156c28b1cc50aa6069828c8473184c11c42a183a642c2114c2291cd10a6e260816b0af616ca14cc0291cc50a563af84ac852743f4734428d80520b3c69c428b801a397a112c03704490a2602d913c850f42049598f9c850b0aac52f40f9855601240b98f7109ca006400e8278805303e416180291d1d080e2ed8ba480530b0c63b80f900863a840068e9b005233c45c982291d4d00a60068e9b040609dc711802921fa3a9a101c00d04063a6a014c0291749080e26781730bda409c1208e451596162c10184cf02e617b45658e45048243f49d8829f1a3a3e2c13d8257046606dc772420396e609ec81d820285031fb413fc5ed099a4b9213cc5b304f216c213ec16b2086409c2ba81f902ea428a0cac195234109ee3ec84370fa109e62ac801084e300346a44253801a3a0a083d0fd1abd001e138800681f3041c16180f903ff003474d4107858603e40ff810701a641ac289805104ee43f498f8230820f0b0c63b81ff020e01fc07741078986470475c86131f3615cc6408e4b0472041a0ffc2c303fe40bc12982bd1a5d094e161825303fd09de2f28e2284a740bc12942338fae419c221823283ff03c41618c7701d635740ff825385a6392a118cd311ff6131424c807b090643fc1188b4f097a21dc471825284eb43c400682d51c8509c67a985d71d8d09be73e8b911bdd09b60068d5284cb179468f425f85a6390a05cc7d901721f5a07cc0f91d4107fe73684f30c2a13b431284c3129e02cc12085790ae6190c70382a903fd078e72383591b8104e60f183c9027101fe0288f6900fd03e613290f101f107fe2f681090e5e097c0ff4175870e05d47824267a0a24102132c2db1ab1097e7c582578f6e1f5a129c25316b507e601381f884a71a743b4911b16b20e7c7878b32849b0b5416d8d2a849316649184229899a18fc25d865d050617ec114423988ce08e2120c4cd02ca163c813423b9f1624a499f9067017211da11cc7a5125108c603785950b4612b43278a5e8433222c44e821389d2476203fc09f0a2614cc26191c11d7201cc255863d23e601fc2cc862104a216543e887850426090a0fdc48d0946159499641d7806e12e495e41d1809e0a9409d41b9a5ea31ba09bc5b3026e074209dc61f027506b626681fb03fd06362c584a6827306b40c640fb8cea11cc314409583ae3b9c0518242805b04e430f81b9012a00b407d9223043108be25c826682af055c71241f9802607e20f3c75d03cd08ae3788ac880ff1d8403f42298972225a111c611108108863ad887c843f014c27e421d899a372a0edc7590cd906e60ed81390c3e4f040dc813901ee187c36e82a5258a48747a2805308b24cac9ae867f0d0603ec016821f0f3a1f3439790d10aea16342d641db8272087411081392446076c07d802d0431088609c861f0129076e09c92230dba0a941a181db0c3e1aec99f421f805e318210cc2191ca20b046a04219857e0b2c69a42138eba1e1c397855f0ab616ba0fcc561002300442c9402d827219e429886dd0c7e3cec01681f9069e0e3407b8f7e83f31b7429886790c7e3cec56791af0c3e402c30b87bf0f821aec0fc82a904ca164456f402d8dba19e409c861f243a14c431f9267005a) (ReplayFast.packedGroup 6 0x2c25c8e01047208bc8cb82a70bf622143f98f15034a07ca00fc01f1e29017e02f822b007634e401d8e51001601c428c800d1cbe022c0cf8ddb043614cc2f6816b2106026495484f10a060252045c00d1cbe12e478a92a71eca1fd43f985650bf61fb4442812d0a8101c629b803b01d5017e01d800b0a6e02dc3658537054e399c25c8d810a3a016c0459167044a4a942a081d704d20ebc4418603051e3b2441490091856023202ec8890442177201dc03b0186003402e803b001609cc02f8bc92042365a02fc4b904e6016c06c805f1046016c0a082270225017e25c8537005a016c09e805f17fe09f202fc51d0972180c76d807110c6219c764888727250176091803b001612e42398273026a367c06c8d75045e465c2fd88851106221c04387ed00ba367402f8d7b215e064c33a92e91ad62a4c6b3814f216600040028283269235ba02fc515097203646ba822f006e465c4428865090e1d0444387ed010e220c2fd8bc9178e2f0c04f84730bfe1bd49e086970d2a0944334867b0f461cbc95f809d25d215446c487e71ad6223c54981371ace00140a790ec80bb12e46cf80d91aea08bc01b9197110a21942438741111a209c44387ed1116227444185e5178e2f0c006812308e60b2433586cd0bfa35ec152900f013a16dc38887e7119e223c457813700be0174916937b0d5e0b9c17c85d72722212c6c4844702aa084209bd0b30ad904d600584b900b600ec06c8137026a04f437a895b03a205064118df8827b208c71141379046389209ac05b2099048e28e851b1b3d00ee005803b024612e429b802d021a0b3c06685190269048e01d827304ae09b201dc1230076002c13981370282033409e800d0286390c30f92bf059639d20a1c113001a00dc25c88f90bf64afc16e8e74827b0334120853300e600349a691d9099a190c31e91f30b1e162c9d4813d0bf608ba0a0cea70a36033409ace23006e12e413b91ef110a1fcc4328f150326132c09a8247042904de091803b001609cc09b413d8dea4e2476f939d2652110c13341379aba1bd409b8d1f001a354c2998073176200dc25c91d9099a190c31e91f311f2163c2c585fb27123b7c133939d26521edc885413783ea0592096c6cb04fd048e00584b9024604341364123801612e4086803b001612e467e8d5d00b6090409188231a3d048e1158fc2807700ec167826c80770a6c1678d5f00160b3c2738037007612e43668bdd257900ee16793b2801700ec0058e588077002c01d81231cce00348328e5e8247002c0068e5f0076144c1648e6d1c5900ee0058d39001a397c16382cf1c5a45cc733400b801600ec671411d83a62c6201dc00b0076023a05ec2cf1929023e0068ce68077002c01d85131cda49f48328cf0807709cc005803b051233c201dc2cf1931002e005803b011e094c13980bd026e0c243748141024502f6892800d1b7e003402d80d90226053c12a8de5151a39d40d182b8811f09cc12b803a80a301442898531098204b475c8109011d00ee01d80c3001500ee00580bd04a604dc0068e9d007641bc74d403b801a1b3406c8113007636fc0198255029e37945538a8d096239d47cd82df1c8500ee45c84b1007502f6005811d017a14dc6c88e8f00b60364709813d152636ec019814f08ba43540e986c71002200c0c981a30fda20948578e6f0102084437a8283088a0d0c5fa87a702864afa09ec0d91c2614746f091010ffe206c40c8dbb148604e69938e6e823b02f46c88e9100b61b3406c913d1c2502f605e811d20ca367208ed0f101b20474546906504c5047608e813904aa41946f641398a2643fc8328dc4823b419471140bd8a2602f4736813c817b036405e8a8d023a39f416290f11c990476366805b227a43c49ca40bda1e203642899395017a09540c040bda1fe4c2a01dc8531f99002e09c800d0076002c9338e82801704e401d800d0a6e00b47548e9b04e604e4150803b1d52002c06681130bca0c240068031023a36fc0a78f7518161fd40e487ed1d76016405e411d89b200342bd90e5020b0b84721400b801a0334089800b1bc900ee09c82730076003412b8e8280770a8409c82730a6e0474006802d020a365c74d8c6902260d4c80882e305c23dd40c38e751c8600ec6df42a182720a84139800d1a922e8c81042a184e60a7e082826c85330a7c3e94139827235340068e831f921bd42669089273104e6139813905320a840068c69208d0a860ff82a1001a0b849988e428543354c57b8d5e853304e4139829b05120a6214dc2cf0a6e357c08c8165819a347a09cc13904da00340b282cf1d350596136800d058e35b4721413984e60594139829b059e33f402d8d5f0d9a44f468f84630cd61bfc09c902b267e34443cf910b03b225f480a429b85364cc417082e31c690a6e6a1933105be34b20b2c29b02c90a563b08294853746c414ccd5d26624efa0b2c16505361b2c30e8e5309821444383865d0ebe18f482842898c3a13049e08109208d059614c91b10a323574144813902c90a7e83187a7082d0a6614c829b9cf60b2c6ae429985320b2c6219046853345cc7e141659b3a37b43ba90051b8a3b2444181650a850a266ce82891c450a3608888bc850f0c4421982858882099e378817c83ef00b407c41bf8a6e1b2c05b408fa03618ac04741658bc60a6a096c4c10259)) (q (ReplayFast.packedGroup 6 0x54003800d1d3600ec72f827501a6354a01dc007001a3a6c00080d51fc500568388000800f000483880068017220c0e98170800f005429b8007002e005429b800a802b0004838803b002e0054000902f277d00ee00080d5002e00548388d5c802f000429b80df012d005600a86830a6e005c005c00b01d9005e0008017007640bc726403b802e000406a82e11abd005e16786cd0002035400a8d1f010e33f200ac683000214dc0648007800e02da005c0b7000213148e08eb900de02bc3258f910b324dd2003c001098a02cc00b806f0ca2192c1248f90800b3b2400340018002002c161800d000a3a6c00a8001001a00148378e82802b00546b680050002002c00682bd1c8500560028001001600345ab4005807600142898e6d0002002c00a9320800b14dc000800b06360014075401580761304288802f16ce1874729800f002a15e42b9829522ea0562002c03b000a130c75c80b30c9601fa002c0050076419401d8537005a0004005802f0636130c059806901e100ee000804300e200ec747804f0002002c18d853701360c6201dc0011d1e000429b802d1d2201c4000800b0a3600ec10c80010016030429b845d174901c6000800b00e214dc18d80ea80e30004005802f00e20c6c41b40718a6e0004005831b01e214dc01691d900d317b404c4043800201a4005403b8a6e00b418d8300800b000400582c11ab900060388001008601cc01d8cf31982003467380050da6077489e4005800200ec0068ce71716010c6798091000a0784021800119e601c401d8cc1001a339c0ee882280770004021803b0a6e023418d80f919e501ce01d800119e101c601d80010a6e01c418d82a7008603e4652407180020014139807100e6030c0068257194101ce00280010086024a038c001012a023a000c00100e2016c28e803b097200a44744071800200ec29b831b054e010c07c8d9e80530c6c29b86cb0051010e03982c300e60234021807119820584914809d83a62c1a038c0710086328a038c07101860012039c043007633c2021c03b000214dc5c982c30636120c021407180e601c401d8537013a0c6c36882a70142321c64581d322763b1a050c2c1013b0034039803b012a02f46744073807601cc0004071807601c40398c99058201c2039cb930a6e0c6c1538063858233f201dc00d00e6339c01d8537005a027201dc07300761b44050851500c6290c655822b198248dc442881b21ea32cc5c882bd1999018e039803b057e337201dc0a100e614dc01680050076023452180c302262e145c4819d1946018c37a80c71965044e0398cc0818f06cc23287a7053102860398c990582025204cc4cd013247ca04ec07319e502662c792f50c861bc411d407380e6000404c809d001a14dc0168e9d0142290c006803709721a0c239851b0da247ac0eb9191110a222c3a0889d018e09146df8c6505d604b2063c4b923d6221c3f68a430226003472192171b7d028600682bf1ce9027604c807300020034060809d1726365a04ec073018d026600680730132354a039c09900020c6c29b802d00e6027405081170136013c08cc2bd1c99045e01b84b90a6e00b4680895302921222050c09d00e60264000831b0a6e2e4c67e809b009e0af46bd409d80e6000418d8537005a02746cf81230232045c077409d80022e4c0ad40738132000429b802d02360f5c0398d5f148614540608dc71c4a0af4726881904dd01ce08d80730a660284000803709721a0c239851b0da247ac0eb9191110a222c3a08835113a04d45218515026e09140278b9105d619d487088790c5e16d42aa84af04860514283823505760d2404e41378e8211cc09b8567057a3044175809c826f0af46d641358002046c18d8537045603c208dc0010a6e00b408d82bf1cf904b62b3809c8237000428d84b923d6222c44e86d10425046625c8b6e822f12e401b8953091217ec91085650d9609fc3fe88ec818f003429b802d1d39027604e867110f21acc35887770bde21ea04ec7570eb21ad204cc2c1000102560008c9904e6002c00080050076023404a8473007a026428c8cc11716328c67881611d8a32cc8108cf30d9a0b840a992d1199a16d40c981732745026603980ad0a6e002c00080050076023404a8cc119e204648898092812b326429b802d198233cc3508cb3040e3112046c00501b201c60008071045600ea045d1071fcd017685f87f080770174002800104e600ec0068ce704ae330467980c3194605840e9808b162a33c2045c1d319e6337457e8ec911060b1491b82811999021e0e98b07246d0026004817e80e3326402fc2cf19e1017600280d90077000464c800125d5001666a800180e200ec005853700020a9c11c8e00800301c402f803b001600dc25c84730a6e00b47008e690a3608048f7822f110a220c44385fb010e21943f6848700ba36d40a790b30002001414181f3034643b408b93491c59017629b802d1cd2309c02e8a931bb501763a0887f0a364c9433985f100b901c601d8519001600dc25c853700e20a9c73381bf011a1502038c03b00be002c29b802d1cd2022c6da80c11b0202546ed81ab215e01c204ac0370972401407a81d90ffe24b46c691f88117017c060808a811b0b2408d408b807614dc0168e691b02017c00580c700e3256c716405f807634e401d805f0a6e) (q (ReplayFast.packedGroup 6 0xbe01781bf002d00be87e8c98802f046c87e80af002e03b416a802e81db03c407690208237089c0d590fd023507162f5817c835706ac87e8c99037f131c0dcc50f222106ae11381f6834f00ec0cec0d50135062684283510311061e2858f2083031c6481c417d8dce3c24279817c82ff06dc3d8417d8a5a18fc0e387dc82e743f40734171811a035c65d41659bfa0b6c70a41618df6039a0afd1231d39057604c815b8592002a0acc1970091055629684c91101054e87e804482a3335406b809c81ef0a9437a861f01ee48741828faf211e057c7a28c40829317042e1862722c50516865900882873d6460a4003852e000a0a0c66b255904f60d881728277170490c4021804207e209bcdf1005904d6370802c825b088c76a41238dd2069a08ec4f10a9d046e66a82db19e1000600081e280470004011411780022bfa044c0010111044e0008ac4820f000466f40ff80022fa2078c001170103b60008b8281d7000463a40d3800239e2063c00118e102f60008c78815f000467740a18002388204ec0011cc5026e0008d58813300047504095800231ca049c0011d1502460008e80811f0004744408d80023842043c0011b7101fe0008dc080f300046d9407380023a8a038c0011bfd01be0008e1e80cb00046f5405d80023752024c0011bd101160008e9480870004631403b800233b2017c00119a500a60008e3a802f0004665400d800237da005c0011c8d001e0008d4a800b366c000c00b0a6e00140168007001a06e400084e501921a0c0178e9d0a6602cc8f9863d0c86162c2c780172762151432880431ffe343c1424017801614dc002802d005200ec0068e9d000e000427291f30b1602cc321863d03720324341802f02ba005c0e482871ffd005e0058537000a00b40008007005200ec0068e9d0a32005c2f28f150fee20943f8887f09ca47cc2c58583016618f434181b9005e083c2f084450f5a099a00bc00b002d00ee0008537000e032404b800b000a00b47124029801614dc002802d0002001c05f8d5e800f002c0038537000a00b46cf400b8002139400580c9005200143788aa9000a03fc000400b8052029400085370016025c076400b8052001c00593c28053001c0028001005202fc01d86d100ba01945218045246e221440d804880cb00ec0008029017e001c0ad405d800200a405f853701aa025c0038d748093359c87a8d6a8077000401480bf01aa001c6c040298002139428d853700760c6c368809704da099401480b30c5e080a021c0050d0600bc221843502f900ee0008029019234e2014c00719f9002e0058000800f000400382ab042e0012005c049000a14dc01682a30275001e29b8005005a001c08c8537000a002c00380708017002c0038537000a00b41638e4c802f001429b802d00dd002e000800501aa010c003c029000e002c36889d2800f001c239800b0da200a400b851d000a00047168d3903a619d457e87ff058a21e472885bb008a376a003c00b005214dc002802d000e0c02014c03b058e000415780290076005c0068e432762074c9cd805d1e2900ee000800501aa0abc696800b0d96005c28e8ff90c5e074c33a82fb15fa2014162889d1a861adc3d387ad0ff1002e0058065007614dc0028071805a39a2037c0071d21002e005801680cb005c006851d0a6e00140168001005200ec032803d1d3a179496882af27620572032c03b0002001406a80438a6e00b46af403b810e005a014c029058e001c71e4029800e000406a8d4c802f00a416380171bf100a600b81e5002e000406a8d1e800b0014000853700762e7c6ce8065008600a4021800b801648da032c0430a6e000418d8097000a388a021c043000a399a021c0010a6e00ec5cf80051b3a000403282a3000a010c03f806e80d3072c765404380d201c403280010bca074c86380431815019603481f50a6e00ec03980a5153601cc032800100de001415793b1058e36ba032c001007614dc5cf80051b3a01cc0348f750fee20943f88ec903420004037807907ae001428e81cf21fa17940e990b7181646f410780651d4e31ec63f815105fe3b8203cc00500f239ea03fd3b11b8901e600282dd1c9501ce03480010a6e00ec5cf800500e2360c28e800d1cc217940e990fd1cd606fc583854280e3000406a80051ab901be00281fe80d3001403780691c4501be00280010a6e025c701403b800a001c7474005859e0b0c03882c3000a06fc000806f00760a4c002828a8077147429b8001012e080401d406f800a01ba038c0050a6e00040388b9f1b0101c60038e5880df14dc00080971c0100ee04e8542800b000406a80010a6e001401d8097153500ee0008537000a2e7c01d806f19fa0004038811d020e0004272800d00920c6c12e82af174e355c374938708ca0c0c18390fb266e467a038c001023a09b487e82cd1a8d01be0008537000a2e7c03782c919ed01be000806f023a00ea037c10704d900ee0348d1e800b001c0008519002e346c01d81bf1a6648dc006888b1106352444e90fd09a23544002907519f500ee00380171a36179400080c919f600ec0e990fd162a3542034c0df0001010e02c906c8077001c1384015872649aa003c537002a07dc0034015800200540e28006802b000400390fd002a003429b8007005a35c200ac00101aa000403c829f000f) (ReplayFast.packedGroup 6 0x448c3ff881b2182065c7b740078022001c01080ad0bd603940be4007803e0194003801b815a0294073400780420044003831b04e6003e3778531098e04243ee863f206e048c00d800f031a0c1c79d8f991f623c240aa859d0cba1d3c09840218022133400881f70a62042418d82732041007e87e80118dca004200ec1a51ec1006607080968023046c00884df0a5a01940038019003e00740b580e10bd63dac27884f32082409c2ba859302e2008416780648043240401082c11cb500860528f150fe201b41188e60803b006403280a5015a039c03280a50022007c03581c3015a0064003816f008e137c2f4805919723d5413c8021003a04ac9a3816d214101ae00c8065014a02b4073800700ca004400c801f0a5a0294056816f0bd2235402c8cb909e215d42be859304c2051c0808b030fb1007e00884df003e001c0b581b7025e038400c806b2082409c9ab857502e901b67648fbf2246076465a406b89be17ac7aa816b00a607540138278803f00640088065014a001c056801f071e1cb42c980598bd2039c0b78dcc803f00640088065000e007c0cc8e8e803f029405680e709be14b4023816f0bd223548d98cb91eaa13c413c8575003a164c9a38147275e007c17e8f150fe201ac7c38de6803f0b8400f87f100d6374c7628df4803f0b6c00f401980ca029400c8c5715c20044072852d000e02b4036811d00b101b6008801901ca01940718e83015a0734052852319c6232c7b040198022019400380e300320c6c13980e5059e132c78a87f11d9201ac70d90d519d101ae4358ec90a5a235427991af0bd2148c0338ecd05ce1b0c362862f0c821ee425190d10b06373200cc065000e004418d827301c6006402cc4df0a5a17a423288d50fae1f649b584f30f724d7c14e90d1197215d40f38335238500a672184b51999006618d8273007a039426f852d014a02b4152811d25624eac2fd80190aca1234611886318323b24146401986ce014c12d823d03fa3e8410f816321a24e9c22a8342802302dc02c80650022024c170802880230194056810d00d60194056810d0962016400382af1a1a00740b78019008e4e247fc81810be618b4008857d0b5d016603280ad00b2037c04782cf030a043202cc065000e0164167809280b302b4086805900d70b3c0c24059815a0a9408684b127560244069803d015e19fc18d827302de4d1c093805900da01ac1b5808901fe3b2c0e493611fbe2c0c92f4089814a04440448eca815f02b42918d9481230a94052923d003a4d1c0744065824202bc03280910bd6038406d852d015a1b9c26f81371ed6353c64d84f3027e05f46aa413f806e12d47df87e910c646b409f848882eb164c0ba925482e306a40ef412180ca02bc04880db158d02be03280e5012307dc057806582e202440328d4c823b03f402981b106ce3e7496a813d0242168c08e417180ca023a063c05b096a2d048914065823606e403281bb01ba01ba032c1b902e2001c06381bb01ba034c02d90d50ffe200440d88650fda071c0e7932700c9073e06e8086838f0c6c13980dd009a06bc07e8257038d031e00380c7037702440fb40c7a1aa20043f687ff10ca06ec026805b01ba02ac279821d039e026486a880110de074c293803700b611cc0638045009212d452d83451eda4054915858504d6076a0e7c1bb009a03f40e3cfad096a01120dccd1f02e201ec05680e701361bbc18d827309be095c0d5d0d5100221bc0e98527006e354c25a8f6d068a3fb49154171823604940489155024a05960718c98824b026c0fb80d50075046e01684df024a00b2078cda71d8a3682003c007005a03c426f813681e3001c2f4802c802f42dc68f4007802e3a3c00380171b75001e0788017000e023c072819881e3005c003808f01b63532003c007002e03c40198aab014e1fc476490d51c2503c600b808f0a5a48d46a64017802e37140788007002e024408d816501ca0b04733416580b6431c711411b802e3572078c099002f001c00b80f102360b6c6da411b97b602b408684b504ae36fa00bc01701e214b491a8d0881e30b3c003801701e2046c06d86e70a5a00dc05685eb09be3dac27981c51aa612d47df87e910c646b42448283273d046e03d84df0372041605680e681e3039406e831b04e600dc68f8257052212d46a94017859e01fc00b80f9015f036404d4087859a034a00bc007002e09cc04384b5008a095c04e4087806e0a440374017863603e2003c017000e33c200bc2cf002e021c048c50f1f6d021e0038c98802f00ec003c0af1d1e021c00b80af01e2024400380e102c903c600b80af010e024400380e102e2346a048c0911d06019c16d90c71b61024600380d71a99021e00b80af01c6001e0fb809101aa03c40438177000d03c606f808c815f02bc078810501c62c02082c0f1015e0414071811b01c2092a08dc0e301c21c82082c017015e03c408d8e9b0a5a1b9c270911109e646bc9878f750fe23b2463390c7225e016417386c50f7243ec7b88104823705dc0574079858201e2078c0af01db0b3c04c40af802e02bc06b8d091aba038c27091111aa6151c373804100ce148c2708d39059223bc69687ff10020aac432886f269e3fe42fd862f03f502be0ce80f8805f43d40244017805e43f408d801703da333200bc31b04e614c400b84c70499)))) (q (q (ReplayFast.packedGroup 6 0x1bf433240258bd2009a00fc0fd01461c0426f82a500a64e24332819b004a1d1c295801f00a21cbc76f877d0fad015607e84df0e02028c07287d904f608a43e8833d0e2a1c8c2e1906326ae19940c88053256607c40cd858f1b9901461c3839300ea06b2025c0770c86382a023c4b5010900e6072850b0bd2362c381804a804f137c0284021858a034a00dc529011602d2008c05b05e6492a006c0110002009c039802700b2006c013800d00fe01240b78f9d020d006e00d80270a5200e402382a3276201140378067032e0084076822d011d011e0b782a302fe041a01cc055004f038c00d4021807a01a200dcaa9001a006c03c89f5003b187c15584e280370b0484f884f13e90046167801b0582399c00e80e50036009c6f680ad0042006c02384d5007200740088529014a1c047118e9b03a614ac7b084cb023a085202fc1b1275e420489581f1072e0812023c01d0072307c00d8e8e8073006c00682b48037007400d889b183e003401c401b80ca017c00d804700da0b0484f816713a501b6160800d1b69017e00e80e5003a1bec03280470a1a00840088529015a01c40e98f610326017c73b80fd00d9017e032804700be003416382071b59017e00e86fb00ca011c16082730a1a0294056836500be0b1c60b810d011200a2038c01d00ca011c05280ad00e2020c02f93a88113050c00fc575003d020e00682c7040e368a038c00d00e20b2c6d2407180ca011c00e8021002241dc07e86fb0a1a00c405680a7032601b6038845b00d901c627d850303d101b62868699217613e437b4047803a00840088529008e01b407280a5022226647b0406d8106011e16080271bb600740728021002214a40888f61008e009c6e78e7f1e2101960138de10582007400680a5015a49dc9cc805f040e36c202fc167027a13e40b0811c80bb4aac0674027804e020c013817b003a008405290050ffe1fcc02e8f1501ca266202ec021200a1ffc40d801d00ba307c01380e50272384a02ec02702f60084056805d03d605ec05281bd001a36dc80287ff103616ec0ec819f03060f9c1f083db151e29fc79a8a8080bb039400e40278042004483b8021002203ec00e805d183e009c010803102f6039449e80a680bb009c0bd801d001a011c6dd8fc7236236b41708dc4808f007400680e501e1009e0068027160100e61638dac804f008480287ff10ca006c00e8c1f008e0b6c0138e8f157a4e62013c16b00422aa484a81d50aca009c01c807c808f007460f802100b6004472c847324b50076023801d00be0b1c02e405f80aa011c00582e101323d6c023800b05c2026404782dd1d8a034c115806e80ab003403f4047801a01fc00e80210022011c62380ec808f14a402490050b76201c52b808e803b0074083800d00fe059c02c401d81d60254006807f004200c402d80110a5202b403790d503a620043f6801d01a60d94163800b027a4b547ce85c10afa05343978081047e15c2010c03b059e00846788d8719cd00861678cf10042039411580828043042c02380210ffe1fcc056810d0962143437b84fb1e2a498c9d08cc0804300846714047a2320042010c00d183e32aa008c00100223a440108001008e02b40398c83190a149c1608e6900aa38940e98ec51ec237bc16382cf02ae3934753813d0df6052202ac2c11cd20394039401180020042023c00d1b8d00460068dc7183e01ca006c00d0022011c02f400d801a361c032401180b6431c008404780ca43f40088f750fe23b240088047001a038c02a912e808f011c008406ba44e38b2025c04b01cd0046035800d00ca131c16380111bf20b048458e0080cb0194038800d00da00440568e1909aa384c7e393a880e3004405680a500da01ec073406d80ca01b40088cc080db01940368011029501b6071800c80d700448b0406582ee074c006806b0a5201940d08f6101c6339a035c17700023a72032c06b00ca2b32035c177001a397c119889b04bd01960238f750fe23b24241800703a6057a006c2c1000201cc008804700e2041c0088065011a11cc33a84eb1b9e0b1c167800d040e0282023cf750fe23b24023406581da35b402c405585d239a2023c2fb225d004602a82cf00220b1c04c8d6d00150046008805501d90046023801120c2015403287ff0fe6478c11580d280cb0154047404780aa011a02cc2c70015015616085eb09be039416789d31cce0146286915b0de6187c4594047800201ca010c00119e50046010801101ca00ea010c10b0023037c00c4001800e000400885eb030d004601680f9000e136401680990022014400386e90c4a421a00fc58b0275004604d8007005a43c40ae4001800e21840378001003e00b400381d30022011c0ac8020808f15ec02a80fd008e064c07f813301a602641b3805185c2002a023c1d30043149c0104011803e00040238011005a0262008c1d3009216ec008804505b60b849d8809d0546002a023c007003e00041778106803f01bc000801f005a045c0e98527034200867b0803a803f01bc000807f218e019c0a94001800e0004892809a8003049404d806f00020a343ff881b000700bc03f4001800e007c54680d3000e13048e0856500fe02540a781a300a243540008002803f01bc00f802d000e2a34069807f013200cc14884b11f360b7c005401f80fe01140b480488023) (q (ReplayFast.packedGroup 6 0x307c6a64001802200040068d5f000e11cc00a805b0cd6405400d80070cd609cc2398019002200540018527001a02b400e8d111a3e43543ff88790b6a1c0426f81ab0a56017c008800d1a862ec413980070906006400180010d0602b42f480551f560b7c00f8d2c803b004400e401b8022003404d80e5003301ac008c0030022037460f850f002a016c00380011cd239643358473202a01946ed4011800609cc04e80110092006426b856501b2005400180110092425c0478037000e01bc86a87ff05922194005848700c201f200cc007000600440249097011e11cc07e81af000201cc33580eb009a027c00a852702d601bc0e990d50ffe031c1648879008a002c2da8a0321024342008c003002244940474011800e00040088072802b005c00c80150076035404e4019802a037400b8150802b005c006801d02ca34e2008c5bb08e60b9440382fb2151000e00c80150022000c28785e9003600a401080db1c02137c8148fc70dfa384c6c580471c3100a606d80708043001c06d8d231c01006e06d80d71981006600880dd00050056008800301ba005401480110006143c01085e90dfa362c0418150802b006400180210a4e001c91382f3100a200444e87ed05b2050431780150056006c02d8033029e014c148402b80520044001850f004239bc01585e900d2382473a40198006004401080011cd200e401a80188073001c0008e6905b239f201ac50f172200d200ccdef05d2006201ac001023100ae0038cd505b23372014c01121e22b04003401b802a0044001850f0042001c66a82f3003232cc5c8927c802b000c06b8010800700440108001001a006c039806f002a023c0148a8d0092000c12a881f0076200c0ce9227013900a600a808f002243c401580d2802b001c0088015009e056a00ac007000201cc33585270042006c03784732606012400880150366021a00ac007005213c40ad8011003601bc003800100e619ac293802108e64c0c0248017013a01040e980d50076053c14890d50962200c41282a5002a034c0d1820d0416178c22286ff26c9005604a8001015a1bfc9c88665002a2fd46258ad8805300440558007000201cc33585270042006c03784732606012400881b301a600a4015c2c5001500a6003801b00de000403980110cd6149c0108473260601240d980d3005202740c9804103a6035401d814f052243540a284b11006178c41286ff054a082c332844501720d0a014c2d9000d006e00880d9000e0b0c04e4011801a004404d401981ea0652008c035000e00040068d391abe2eb45d886cf0cd6006c6a9852b098e00e400c85eb193200ac008862f0f5a382c8d580771f1600a201cc00d0036354c00380011abe34e41798527015a347c9138805113a0504317924901cd006e0038001001a357c69c86cf05e6149c03380391a3e074c913801b100a1eb42f486fd005220e444e8105088a0504198862f05063fe201cc007000200346af8d39003217ac64c902905aa34b47e384df1a9a1bf4023403581ca003401a8d530042038c64c80071a3e01a46a68fc7276500d60718007000200346af866b17622eb40108527015a14ac01a86cb0bd200e407288d50096353468f84f100a23b7c239930300521f648338d1120c60e0c2218179032232e40818b72806b003464c8035000e00046af8527007e18bc03682fb1fcd01b670580770a56131c8d5800d17622eb43d685e91dbe00a201fc007000200346af866b0a4e453201ac00d1186201c86a80e51a3d00a637e87d680430034684807f00f2005e16180078052001c00b80350411005e00b80d7004100a6010801700da00fc03a8029010201e46c380dd010739640348e5e810300a403680170042001c06e8a43036901e606e8db480eb008400b8f3d00d901c60008e24807f00a400b8021007e0374700406d800e00d415e8e66807f005c06d8020806b008406e8017801a3574010803f01ca008401f86fb0a1a00340718c9900b6005c01a8c1f1a9a137c0368d8b008e354a036c5e9004100d6003803f001a347c01080e3193200d45d88bad1a12053c5fb90471a9a12d46c38d5280d7003469c403f801a34e4014c2bd000d008600e8001000e0264039809501d6002406a803b00b600a43ff88350042290c03f906f0dea023c23982370cea0bec01f82bb01e603d41e18049036604540c740298012035401d800120c201ca004c2bd0139001e00380290132002400ec00d0135002685781930a2a0004039800901a6290c5c8807f009203d417d91a08013003400481a70045002600480d900450026000807305f614a402d80b10ffe20d440d90af032601bc00e8a930092072c004401d815a01ec0778001215e027c07b4009878a0bec33a8008800f00a40128007003a143c6678e9a800f007406b8cf10dfa007406e8fc7000e3a9c7478e672052137c2f48047900221bc0338523096a128452d862f0b0600dc3ff880110ca1fb485a8085029a01b200ec00d1aba003444d8d4d0002357c0358d390c3e007464c805b006e40a440087ed1b0e4d3c6a98283008d01ae30f8c9c8053002c0068d2d01ba392c79e8527000e393471e80db01ae37e4666806b006e200443784df0de6361c7218029068a4654915406d8b560a0c2b2810f0cc101a602084b50521019602681af0155014e04084b10506) (ReplayFast.packedGroup 5 0x16017800080070344000c00509be0004010850f222200e2000c03b00160014380800701ba008460f801101c6000c26a801b0a56039400b800d004600cc05382e123ea000400a811d0055002e0068033000e001400580dd0042307c008800309aa006c00780190cd6149429580e509be11cc3f892e7108e00ac2da805f05c60072006c007000a307c00880370042009401f8002800f001401380070026003400f81bf02e5007e0e28004801b0014263800d26b1004e00d80310022007c0138003000a137c0098033006e04dc01085eb251e005a009c0050a5a004c26a82db0051009e0188005003e00440018039004200f40148041002a010c00d928f002e17ac0138044808700a401c8021000601ec021804585b600ca021c05d0009010601482d3004100f601c8021000a000c01e803f9b0e135400d403d859e00ca018c00510c200c40108039806e001400c8039006500c6002803d1f8e00c400a403d800a142c2698eff00ae005416e801d05c200cc8d8803b858200a2018c2e10065008e01e803119c5004e91a8020801709cc2f480070a5e031426f915b1911002600580230011002e0618036801341bc00580370012031406940098cfa1c9c392871d025a14543d0867d0d361a6409a803704b20022005c037018a004c069803f001500be03988690089002e33c8009806e02fc01d85150182290c039802f172201bc022800b06c6002201fc3cd006e025497a84cd0381004e01b8515007e034c00992f5099a47cc059858b0c7a010434b869b015207ba020c64b24c1004e01b80bf0076290c0608013005f023c037807f008a00bc0a7881d0fda2ac2009c037017e03045218515013e04a40d980130186010c02083cd0caa4982020c3cd0b82186c308903b00821d841cd838909ea16ba021c2430176062a020c5c1210a062481d838f07024e049a1403f818a00de00280dd004b009401b8014804b009400240398072036c00b40398072005401f8fc7002100fe06e802900720054287803f17220b6400e403f88e619ac015803f20fe007a01fc0dd005200e400a850f155a0afc00e403981ba00de15e8028806b4bd4021400180023122019c0011b3900ae0008d6a805300046c04021800233f200fc0011acd00760008d88803700046cb40198002367a00bc0011ae900560008d7a802300046c8400d80022f22003c0011789001600080048007000c003800d00023604065809c801b000400380c901c60012003c0010076000c66a80d11945000e0008003000e001406b8062800f0b0405f80cb0135000e000803b19460b040628c988003005c00680110136000c0088001001a))) (q (ReplayFast.packedGroup 2 0x400182a6801f000c733400d80060272005c0c50001001e2978000800b34e4001c001000600340078005099a1bfc00591d9063609cc31e91f30b16047c90e800700b2026a002c003001e00b40068004801f000c0078007059e026a007c0030131003606680008017000401a8869049e02f2003c0c30001) (q (ReplayFast.packedGroup 1 0x48788002801b0b0c006400b8016001600282cf0582003a002cd5d05860012004c00901360b0400640018002024a003c00711a9000e00181128003) (ReplayFast.packedGroup 0 0x300120002001c0070a1a0006002800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35789 : (runProg 6 (evenMask 217) (s35789,get4 s35789 0) p35789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h72 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z4528,Z787,Z787⟩,⟨Z1529,Z6354,Z1529,Z1529⟩,⟨Z2558,(R (R Z7428 u46 46) u110 110),Z2558,Z2558⟩⟩,⟨⟨(R Z162 u8 8),Z3670,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z985,Z5062,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6664 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),Z7733,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,(R Z5307 u124 124),Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z6899,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z640 u5 5),(R Z4244 u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),Z5998,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2168 u110 110),(R (R Z7112 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u72 Z812 72),Z4588,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1558 27),Z6456,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2581 116),Z7465,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3763,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,(R Z5085 u124 124),Z1026,Z1026⟩,⟨Z1788,Z6739,Z1788,Z1788⟩,⟨Z2808,(R (R Z7805 u46 46) u110 110),Z2808,Z2808⟩⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,⟨(R u22 Z1205 22),(R Z5415 u124 124),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u37 Z1970 37),Z6943,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2937 121)⟩,⟨⟨Z682,Z4300,Z682,Z682⟩,⟨(R u27 Z1395 27),Z6060,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R (R Z7182 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z872 65),Z4648,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),(R (R Z6511 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),Z7531,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u72 Z381 72),Z3824,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z5150,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u108 Z1846 108),(R (R Z6787 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2854⟩,⟨⟨(R u91 Z548 91),Z4154,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1247 72),(R Z5702 u124 124),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6983,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z720 u110 110),(R Z4412 u124 124),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1446 u124 124),Z6128,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u101 Z2320 101),(R (R Z7266 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,Z4692,Z933,Z933⟩,⟨(R u128 Z1645 128),Z6570,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2696 116),Z7657,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u72 Z397 72),Z3862,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u22 Z1114 22),Z5181,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u108 Z1862 108),Z6840,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2888⟩,⟨⟨Z592,Z4188,Z592,Z592⟩,⟨Z1344,(R Z5870 u124 124),Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z7034,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z752,Z4472,Z752,Z752⟩,⟨(R u22 Z1505 22),Z6223,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u47 Z2407 47),(R (R Z7356 u46 46) u110 110),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z4540,Z796,Z796⟩,⟨Z1536,Z6364,Z1536,Z1536⟩,⟨(R Z2563 u52 52),(R (R Z7438 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3692,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1003,Z5066,Z1003,Z1003⟩,⟨(R Z1735 u38 38),Z6714,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u22 Z2766 22),(R (R Z7742 u46 46) u110 110),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,⟨Z1184,Z5341,Z1184,Z1184⟩,⟨(R u101 Z1904 101),(R (R Z6911 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z665,Z4260,Z665,Z665⟩,⟨(R u91 Z1382 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2194 u44 44),(R (R Z7122 u46 46) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z818 72),Z4604,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u27 Z1566 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2586,Z7503,Z2586,Z2586⟩⟩,⟨⟨(R u72 Z284 72),Z3780,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u116 Z1030 116),Z5108,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1813,Z6753,Z1813,Z1813⟩,Z2819⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,⟨(R u22 Z1212 22),Z5530,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u37 Z1974 37),Z6950,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z698,Z4372,Z698,Z698⟩,⟨(R u27 Z1399 27),Z6070,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7204,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,Z4660,Z887,Z887⟩,⟨Z1620,Z6524,Z1620,Z1620⟩,⟨Z2646,Z7543,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z385 72),Z3829,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5161,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u116 Z1850 116),Z6795,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2858⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5706 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u72 Z2055 72),Z6992,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2978 121)⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨Z1476,(R (R Z6148 u46 46) u110 110),Z1476,Z1476⟩,⟨(R u47 Z2385 47),Z7295,(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1650 128),(R (R Z6580 u46 46) u110 110),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2700,(R (R Z7676 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z401 72),Z3868,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u21 Z1151 21),(R Z5187 u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1885 37),Z6853,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u116 Z2892 116)⟩,⟨⟨Z603,Z4204,Z603,Z603⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨Z2137,Z7058,Z2137,Z2137⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z771,Z4488,Z771,Z771⟩,⟨Z1510,Z6250,Z1510,Z1510⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7371 u46 46) u110 110),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z4556,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1545,(R (R Z6377 u46 46) u110 110),Z1545,Z1545⟩,⟨(R u116 Z2568 116),Z7445,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3708,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1012 u52 52),Z5072,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1760,Z6720,Z1760,Z1760⟩,⟨Z2790,(R (R Z7757 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,⟨(R Z1196 u85 85),Z5359,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z6926 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z670,Z4276,Z670,Z670⟩,⟨(R u91 Z1387 91),Z6030,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2211,(R (R Z7131 u46 46) u110 110),Z2211,Z2211⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z823 72),Z4620,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1580 91),Z6485,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7512,Z2606,Z2606⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3787,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1035 116),Z5114,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,Z6771,Z1818,Z1818⟩,Z2829⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,⟨(R Z1226 u8 8),Z5602,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1996 101),Z6971,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2946⟩,⟨⟨Z703,Z4388,Z703,Z703⟩,⟨(R u27 Z1403 27),(R (R Z6080 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7228,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u47 Z3231 47)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z901 22),Z4676,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1631 u64 64),Z6538,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2680 116),(R (R Z7637 u46 46) u110 110),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3839,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u22 Z1106 22),Z5165,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u116 Z1854 116),Z6819,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2869⟩,⟨⟨Z577,Z4172,Z577,Z577⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5811 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2064,Z6999,Z2064,Z2064⟩,(R u121 Z2982 121)⟩,⟨⟨(R u47 Z731 47),Z4444,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1496,Z6178,Z1496,Z1496⟩,⟨(R u47 Z2392 47),Z7309,(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z4720,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,(R (R Z6605 u46 46) u110 110),Z1659,Z1659⟩,⟨(R u37 Z2712 37),Z7694,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z405 72),Z3876,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1157,Z5192,Z1157,Z1157⟩,⟨(R u101 Z1891 101),(R (R Z6871 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨(R u108 Z607 108),Z4220,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1356,Z5966,Z1356,Z1356⟩,⟨(R (R Z2143 u44 44) u46 46),Z7071,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z775 u111 111),Z4500,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u22 Z1514 22),Z6294,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u57 Z2493 57),Z7399,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u72 Z808 72),Z4572,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1551 u86 86),Z6389,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2577,(R (R Z7455 u46 46) u110 110),Z2577,Z2577⟩⟩,⟨⟨(R u72 Z186 72),Z3750,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1018,Z5080,Z1018,Z1018⟩,⟨Z1765,(R (R Z6725 u46 46) u110 110),Z1765,Z1765⟩,⟨(R Z2803 u86 86),Z7774,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z481,Z4096,Z481,Z481⟩,⟨(R Z1200 u85 85),Z5386,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6935,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2933 121)⟩,⟨⟨Z674,Z4290,Z674,Z674⟩,⟨(R u91 Z1391 91),Z6054,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z7142,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4632,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1590 91),Z6496,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2619 u52 52),Z7520,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u72 Z334 72),Z3811,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5132,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z1831,Z6782,Z1831,Z1831⟩,Z2839⟩,⟨⟨(R u27 Z515 27),Z4144,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1236,Z5678,Z1236,Z1236⟩,⟨Z2016,(R (R Z6976 u46 46) u110 110),Z2016,Z2016⟩,(R u57 Z2950 57)⟩,⟨⟨Z711,Z4400,Z711,Z711⟩,⟨(R u91 Z1423 91),Z6110,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z7249,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z929,(R Z4684 u124 124),Z929,Z929⟩,⟨Z1640,(R (R Z6548 u46 46) u110 110),Z1640,Z1640⟩,⟨(R u116 Z2689 116),(R (R Z7646 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z393 72),Z3858,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u22 Z1110 22),(R Z5175 u124 124),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6829,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z588 u44 44),(R Z4180 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1324,Z5839,Z1324,Z1324⟩,⟨(R u121 Z2093 121),(R (R Z7010 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u47 Z739 47),Z4456,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1501,Z6202,Z1501,Z1501⟩,⟨(R u47 Z2401 47),Z7333,(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z139,Z3661,Z139,Z139⟩,⟨(R u91 Z977 91),(R Z4988 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6624,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z7706 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1163 21),Z5270,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1895 101),Z6889,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z2900 128)⟩,⟨⟨Z612,Z4232,Z612,Z612⟩,⟨(R u27 Z1365 27),Z5990,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z7084,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z780,Z4512,Z780,Z780⟩,⟨(R u22 Z1518 22),(R (R Z6325 u46 46) u110 110),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2537,(R (R Z7405 u46 46) u110 110),Z2537,Z2537⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z4530,Z789,Z789⟩,⟨Z1530,Z6358,Z1530,Z1530⟩,⟨Z2560,Z7431,Z2560,Z2560⟩⟩,⟨⟨(R Z163 u8 8),Z3689,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z989,Z5063,Z989,Z989⟩,⟨Z1712,(R (R Z6666 u46 46) u110 110),Z1712,Z1712⟩,⟨Z2753,(R (R Z7735 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1181,Z5308,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z6903,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z2905 128)⟩,⟨⟨(R Z642 u5 5),Z4248,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),Z6000,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z7115,Z2170,Z2170⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z814 72),Z4596,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1559 27),Z6458,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2582 116),(R (R Z7476 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3775,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1027,Z5086,Z1027,Z1027⟩,⟨Z1791,(R (R Z6742 u46 46) u110 110),Z1791,Z1791⟩,⟨Z2811,(R (R Z7806 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨Z498,(R Z4112 u124 124),Z498,Z498⟩,⟨Z1206,(R Z5416 u124 124),Z1206,Z1206⟩,⟨(R u37 Z1971 37),Z6947,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z683,(R Z4304 u124 124),Z683,Z683⟩,⟨(R u27 Z1396 27),Z6064,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2262 108),Z7188,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z878 u85 85),Z4650,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),(R (R Z6512 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),(R (R Z7533 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u72 Z382 72),Z3825,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u22 (R u21 Z1099 21) 22),(R Z5154 u124 124),(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u116 Z1847 116),Z6790,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2855⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1249 u86 86),Z5703,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6986 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z721 u110 110),Z4416,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1447,(R (R Z6145 u46 46) u110 110),Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z7269,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u86 86),Z4696,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1646,Z6572,Z1646,Z1646⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7661 u46 46) u110 110),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u72 Z398 72),Z3863,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u22 Z1115 22),Z5182,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u116 Z1863 116),(R (R Z6842 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2889⟩,⟨⟨(R u108 Z595 108),Z4192,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1347,Z5871,Z1347,Z1347⟩,⟨Z2112,Z7039,Z2112,Z2112⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z753,Z4476,Z753,Z753⟩,⟨Z1507,Z6226,Z1507,Z1507⟩,⟨Z2435,Z7359,Z2435,Z2435⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),(R Z4544 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,Z6366,Z1538,Z1538⟩,⟨(R Z2564 u52 52),Z7441,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R u72 Z172 72),Z3694,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1006,Z5067,Z1006,Z1006⟩,⟨Z1736,Z6716,Z1736,Z1736⟩,⟨(R u22 Z2768 22),Z7745,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z463,Z4072,Z463,Z463⟩,⟨Z1193,Z5342,Z1193,Z1193⟩,⟨(R u101 Z1932 101),Z6914,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z666,Z4264,Z666,Z666⟩,⟨(R u91 Z1383 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),Z7125,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z820 72),Z4608,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1570 27),(R (R Z6471 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,Z7504,Z2587,Z2587⟩⟩,⟨⟨(R Z298 u86 86),Z3782,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u116 Z1031 116),Z5109,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1814,(R (R Z6758 u46 46) u110 110),Z1814,Z1814⟩,Z2821⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨(R u22 Z1214 22),(R Z5584 u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u101 Z1985 101),Z6951,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z699,Z4376,Z699,Z699⟩,⟨(R u27 Z1400 27),(R (R Z6077 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2271 108),Z7207,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z894 22),(R Z4664 u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1628 u64 64),Z6526,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2674 116),(R (R Z7554 u46 46) u110 110),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z386 72),Z3830,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u22 (R u21 Z1103 21) 22),(R Z5162 u124 124),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨Z1851,Z6798,Z1851,Z1851⟩,Z2859⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5707,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u72 Z2056 72),Z6993,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z2979 121)⟩,⟨⟨Z726,Z4432,Z726,Z726⟩,⟨Z1483,Z6162,Z1483,Z1483⟩,⟨(R u47 Z2386 47),Z7297,(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R Z4710 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1651 128),Z6589,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 Z2703 37),Z7685,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z402 72),Z3873,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u21 Z1152 21),Z5188,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6854,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u108 Z604 108),Z4208,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7062 u46 46) u110 110),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3105⟩,⟨⟨(R Z772 u111 111),Z4490,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u22 Z1511 22),Z6258,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u108 Z2479 108),Z7374,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z4560,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1547 u86 86),(R (R Z6378 u46 46) u110 110),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 Z2570 116),(R (R Z7447 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨(R Z1013 u52 52),Z5074,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1761,Z6721,Z1761,Z1761⟩,⟨Z2800,Z7766,Z2800,Z2800⟩⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,⟨(R Z1197 u85 85),(R Z5360 u124 124),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1938 101),Z6929,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R u91 Z1388 91),Z6038,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u111 111),Z7134,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z826,Z4624,Z826,Z826⟩,⟨(R u91 Z1584 91),Z6486,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,Z7513,Z2613,Z2613⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3789,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1036,Z5117,Z1036,Z1036⟩,⟨Z1819,(R (R Z6773 u46 46) u110 110),Z1819,Z1819⟩,Z2830⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,⟨Z1232,Z5634,Z1232,Z1232⟩,⟨(R u101 Z1997 101),Z6972,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z705,Z4392,Z705,Z705⟩,⟨(R u27 Z1404 27),Z6090,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7230,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z911,Z4678,Z911,Z911⟩,⟨(R Z1632 u64 64),Z6540,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2683 116),Z7640,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u72 Z390 72),Z3840,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u22 Z1107 22),(R Z5169 u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u108 Z1855 108),Z6821,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2875⟩,⟨⟨Z579,Z4174,Z579,Z579⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5814 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z7003 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u47 Z733 47),Z4446,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R Z1498 u85 85),Z6180,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2394 47),Z7311,(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z970 91),(R Z4724 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6606 u46 46) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z7695,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨Z1158,(R Z5205 u124 124),Z1158,Z1158⟩,⟨(R u101 Z1892 101),(R (R Z6872 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u116 Z2897 116)⟩,⟨⟨(R u108 Z609 108),Z4224,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1357,Z5974,Z1357,Z1357⟩,⟨(R u108 Z2145 108),Z7072,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z776 u111 111),(R Z4504 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u22 Z1515 22),Z6296,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u121 Z2516 121),Z7400,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,Z4576,Z809,Z809⟩,⟨(R Z1552 u86 86),Z6390,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u116 Z2578 116),Z7458,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z187,Z3752,Z187,Z187⟩,⟨(R u116 Z1019 116),Z5081,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,Z6728,Z1773,Z1773⟩,⟨(R Z2804 u86 86),(R (R Z7784 u46 46) u110 110),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z482,Z4098,Z482,Z482⟩,⟨Z1201,(R Z5387 u124 124),Z1201,Z1201⟩,⟨(R u37 Z1961 37),Z6936,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z676,Z4292,Z676,Z676⟩,⟨(R u91 Z1392 91),Z6055,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2254 108),(R (R Z7146 u46 46) u110 110),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4636,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1591 91),Z6498,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2621 116),Z7523,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u72 Z335 72),Z3818,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5134,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6783,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2841⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1237 72),Z5679,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2028,Z6979,Z2028,Z2028⟩,(R u57 Z2951 57)⟩,⟨⟨Z714,Z4404,Z714,Z714⟩,⟨(R u91 Z1425 91),Z6114,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7251 u46 46) u110 110),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z930 u86 86),Z4686,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u128 Z1641 128),Z6558,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2692 116),Z7649,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z394 72),Z3859,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u22 Z1111 22),Z5176,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u108 Z1859 108),Z6830,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z589 u44 44),Z4182,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1329,(R Z5847 u124 124),Z1329,Z1329⟩,⟨(R u121 Z2096 121),Z7013,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u47 Z742 47),(R Z4460 u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u22 Z1502 22),(R (R Z6210 u46 46) u110 110),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u47 Z2403 47),(R (R Z7337 u46 46) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨(R u91 Z979 91),Z5041,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6661 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),(R (R Z7720 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1164 21),(R Z5282 u124 124),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1896 101),Z6891,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2901⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R u27 Z1371 27),Z5992,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2158 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z781,Z4516,Z781,Z781⟩,⟨Z1519,(R (R Z6326 u46 46) u110 110),Z1519,Z1519⟩,⟨Z2541,Z7408,Z2541,Z2541⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z4532,Z790,Z790⟩,⟨Z1532,Z6360,Z1532,Z1532⟩,⟨Z2561,Z7432,Z2561,Z2561⟩⟩,⟨⟨(R Z164 u8 8),Z3690,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z995,Z5064,Z995,Z995⟩,⟨Z1726,(R (R Z6668 u46 46) u110 110),Z1726,Z1726⟩,⟨Z2754,Z7738,Z2754,Z2754⟩⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z6905,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z647,Z4252,Z647,Z647⟩,⟨(R u91 Z1380 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 Z2181 47),Z7116,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z815,Z4598,Z815,Z815⟩,⟨(R u27 Z1560 27),Z6462,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2583 116),(R (R Z7477 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z247,Z3776,Z247,Z247⟩,⟨(R u116 Z1028 116),Z5087,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1811,Z6746,Z1811,Z1811⟩,⟨Z2813,Z7815,Z2813,Z2813⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨Z1208,Z5417,Z1208,Z1208⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6948,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2940 121)⟩,⟨⟨Z685,Z4308,Z685,Z685⟩,⟨(R u27 Z1397 27),Z6066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),Z7191,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4652,Z883,Z883⟩,⟨Z1606,Z6521,Z1606,Z1606⟩,⟨Z2632,Z7536,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z383 72),Z3826,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5156,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z1848,Z6791,Z1848,Z1848⟩,Z2856⟩,⟨⟨(R u91 Z554 91),Z4160,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1254,Z5704,Z1254,Z1254⟩,⟨(R (R Z2037 u8 8) u38 38),Z6989,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z722 u110 110),Z4420,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u21 Z1455 21),(R (R Z6146 u46 46) u110 110),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z7280 u46 46) u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z935 u86 86),(R Z4700 u124 124),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u128 Z1647 128),(R (R Z6577 u46 46) u110 110),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7664,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u72 Z399 72),Z3864,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u22 Z1121 22),(R Z5184 u124 124),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6845,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u108 Z598 108),Z4198,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1349,(R Z5872 u124 124),Z1349,Z1349⟩,⟨Z2117,Z7042,Z2117,Z2117⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z761,Z4480,Z761,Z761⟩,⟨(R u22 Z1508 22),Z6228,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u47 Z2444 47),(R (R Z7364 u46 46) u110 110),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z6370,Z1539,Z1539⟩,⟨(R Z2565 u52 52),Z7442,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z176,Z3696,Z176,Z176⟩,⟨Z1010,(R Z5070 u124 124),Z1010,Z1010⟩,⟨(R Z1737 u38 38),Z6717,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2771 22),Z7746,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z466,Z4076,Z466,Z466⟩,⟨Z1194,Z5348,Z1194,Z1194⟩,⟨(R u101 Z1934 101),Z6920,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z668,Z4268,Z668,Z668⟩,⟨(R u91 Z1384 91),Z6018,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2200 108),Z7126,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u72 Z821 72),(R Z4612 u124 124),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1571 27),(R (R Z6472 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2592,(R (R Z7506 u46 46) u110 110),Z2592,Z2592⟩⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,⟨(R u116 Z1033 116),(R Z5112 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1815,Z6768,Z1815,Z1815⟩,Z2824⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,⟨(R u22 Z1216 22),Z5586,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u101 Z1987 101),(R (R Z6953 u46 46) u110 110),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z700,Z4380,Z700,Z700⟩,⟨(R u27 Z1401 27),(R (R Z6078 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z7209 u46 46) u110 110),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z896 22),Z4668,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1629 u64 64),Z6534,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2676 116),(R (R Z7555 u46 46) u110 110),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u72 Z387 72),Z3833,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5163,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6800 u46 46) u110 110),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2862⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5710,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u72 Z2057 72),(R (R Z6995 u46 46) u110 110),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u47 Z728 47),Z4436,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1494 u85 85),Z6170,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u47 Z2388 47),Z7299,(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),(R Z4712 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1652 128),Z6594,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u37 Z2708 37),Z7688,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z403 72),Z3874,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1154,(R Z5190 u124 124),Z1154,Z1154⟩,⟨(R u101 Z1889 101),(R (R Z6857 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 Z2894 128)⟩,⟨⟨Z605,Z4212,Z605,Z605⟩,⟨Z1354,Z5958,Z1354,Z1354⟩,⟨(R (R Z2140 u44 44) u46 46),Z7068,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z773 u111 111),Z4492,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1512,(R (R Z6270 u46 46) u110 110),Z1512,Z1512⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7385 u46 46) u110 110),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z805 72),Z4564,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1548 u86 86),(R (R Z6379 u46 46) u110 110),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u116 Z2571 116),Z7450,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3716,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1014 u52 52),Z5076,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1762,Z6722,Z1762,Z1762⟩,⟨(R Z2801 u86 86),(R (R Z7770 u46 46) u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,⟨(R Z1198 u85 85),Z5361,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1941 101),Z6932,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z672,Z4284,Z672,Z672⟩,⟨(R u91 Z1389 91),Z6046,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z7137,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z830,Z4626,Z830,Z830⟩,⟨(R u91 Z1585 91),Z6488,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),(R (R Z7516 u46 46) u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3791,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z5129,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨Z1822,Z6776,Z1822,Z1822⟩,Z2831⟩,⟨⟨Z511,Z4140,Z511,Z511⟩,⟨(R u72 Z1233 72),Z5670,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z2000 101),Z6973,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z708,Z4396,Z708,Z708⟩,⟨(R u91 Z1421 91),Z6094,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,(R (R Z7232 u46 46) u110 110),Z2276,Z2276⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z918,Z4680,Z918,Z918⟩,⟨Z1634,(R (R Z6545 u46 46) u110 110),Z1634,Z1634⟩,⟨(R u116 Z2685 116),Z7643,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z391 72),Z3841,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u22 Z1108 22),Z5171,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u116 Z1856 116),(R (R Z6823 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z582,Z4176,Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5815 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2070 57),Z7006,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u47 Z734 47),Z4448,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R Z1499 u85 85),Z6190,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2395 47),Z7312,(R u47 Z2395 47),(R u47 Z2395 47)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),(R Z4728 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6608 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7699 u46 46) u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1160 21),Z5206,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1893 101),Z6881,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u108 Z610 108),Z4228,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1358,Z5982,Z1358,Z1358⟩,⟨(R u108 Z2147 108),(R (R Z7076 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z777,Z4506,Z777,Z777⟩,⟨Z1516,Z6305,Z1516,Z1516⟩,⟨(R u121 Z2523 121),Z7402,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z4580 u124 124),Z810,Z810⟩,⟨Z1553,Z6391,Z1553,Z1553⟩,⟨(R u116 Z2579 116),Z7459,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z191,Z3756,Z191,Z191⟩,⟨(R u116 Z1022 116),Z5083,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1786,Z6737,Z1786,Z1786⟩,⟨(R Z2805 u86 86),(R (R Z7785 u46 46) u110 110),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,⟨(R u22 Z1202 22),Z5388,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u37 Z1962 37),Z6938,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z677,Z4296,Z677,Z677⟩,⟨(R u91 Z1393 91),Z6056,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2256 108),(R (R Z7160 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z859 65),(R Z4640 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),(R (R Z6509 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2623 116),(R (R Z7525 u46 46) u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z352,Z3820,Z352,Z352⟩,⟨(R u22 (R u21 Z1096 21) 22),(R Z5135 u124 124),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6784,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2850⟩,⟨⟨(R u27 Z522 27),Z4150,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1244 72),(R Z5699 u124 124),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2032 u38 38),Z6980,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z718,Z4406,Z718,Z718⟩,⟨(R u91 Z1426 91),Z6122,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),Z7254,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z931 u86 86),Z4688,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u128 Z1642 128),Z6560,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7650,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u72 Z395 72),Z3860,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u22 Z1112 22),Z5177,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u116 Z1860 116),(R (R Z6833 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2886 116)⟩,⟨⟨(R Z590 u44 44),Z4184,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1330,Z5868,Z1330,Z1330⟩,⟨(R u121 Z2100 121),(R (R Z7024 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u47 Z744 47),Z4464,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1503,(R (R Z6211 u46 46) u110 110),Z1503,Z1503⟩,⟨(R u47 Z2404 47),(R (R Z7347 u46 46) u110 110),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3319⟩⟩,⟨⟨⟨Z149,Z3666,Z149,Z149⟩,⟨(R u91 Z980 91),Z5057,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6662 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z7721 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨(R u101 Z1897 101),(R (R Z6895 u46 46) u110 110),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z621,Z4239,Z621,Z621⟩,⟨(R u27 Z1372 27),Z5994,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),Z7108,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z783,Z4520,Z783,Z783⟩,⟨(R u22 Z1520 22),(R (R Z6327 u46 46) u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2547,Z7424,Z2547,Z2547⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z793,Z4536,Z793,Z793⟩,⟨Z1533,Z6362,Z1533,Z1533⟩,⟨(R Z2562 u52 52),Z7434,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3691,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1001,Z5065,Z1001,Z1001⟩,⟨(R Z1734 u38 38),Z6713,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2764,Z7739,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,⟨Z1183,Z5331,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z6907,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z656,Z4258,Z656,Z656⟩,⟨(R u91 Z1381 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2188 47),Z7119,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z817 72),Z4600,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1565 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z7502,Z2585,Z2585⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3778,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1029,Z5103,Z1029,Z1029⟩,⟨Z1812,Z6750,Z1812,Z1812⟩,⟨Z2815,(R (R Z7840 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,⟨Z1210,Z5528,Z1210,Z1210⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6949,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2941 121)⟩,⟨⟨Z688,Z4312,Z688,Z688⟩,⟨(R u27 Z1398 27),Z6068,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),(R (R Z7196 u46 46) u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z884 22),Z4656,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1618,Z6523,Z1618,Z1618⟩,⟨Z2639,(R (R Z7540 u46 46) u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z384 72),Z3828,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5158,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u108 Z1849 108),Z6794,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2857⟩,⟨⟨(R u91 Z557 91),Z4162,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5705 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u72 Z2052 72),Z6990,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z723 u110 110),Z4424,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1470,(R (R Z6147 u46 46) u110 110),Z1470,Z1470⟩,⟨(R u47 Z2383 47),(R (R Z7281 u46 46) u110 110),(R u47 Z2383 47),(R u47 Z2383 47)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4704,Z936,Z936⟩,⟨(R u128 Z1648 128),(R (R Z6578 u46 46) u110 110),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7675 u46 46) u110 110),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u72 Z400 72),Z3866,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u37 Z1879 37),(R (R Z6850 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u108 Z600 108),Z4200,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1350,Z5899,Z1350,Z1350⟩,⟨Z2126,(R (R Z7047 u46 46) u110 110),Z2126,Z2126⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z764,Z4484,Z764,Z764⟩,⟨(R u22 Z1509 22),Z6234,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z7367,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z6371,Z1542,Z1542⟩,⟨(R Z2567 u52 52),Z7444,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u72 Z178 72),Z3707,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1011 u52 52),Z5071,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1759,Z6719,Z1759,Z1759⟩,⟨(R Z2774 u38 38),(R (R Z7756 u46 46) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,⟨(R Z1195 u85 85),Z5354,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1935 101),Z6924,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z669,Z4272,Z669,Z669⟩,⟨(R u91 Z1385 91),Z6022,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2205 108),Z7128,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3155⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z822,Z4616,Z822,Z822⟩,⟨(R u27 Z1572 27),Z6482,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7509,Z2594,Z2594⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3786,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1034 116),Z5113,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1817,Z6769,Z1817,Z1817⟩,Z2827⟩,⟨⟨Z508,Z4128,Z508,Z508⟩,⟨Z1219,Z5587,Z1219,Z1219⟩,⟨(R u101 Z1988 101),Z6956,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z702,Z4384,Z702,Z702⟩,⟨(R u27 Z1402 27),(R (R Z6079 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7212,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u47 Z3225 47)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z4672,Z898,Z898⟩,⟨(R Z1630 u64 64),Z6536,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2677 116),Z7633,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z388 72),Z3835,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5164,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u108 Z1853 108),Z6803,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2863⟩,⟨⟨Z576,Z4170,Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5770,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2058,Z6998,Z2058,Z2058⟩,(R u121 Z2981 121)⟩,⟨⟨Z729,Z4440,Z729,Z729⟩,⟨(R Z1495 u85 85),Z6174,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2389 47),(R (R Z7301 u46 46) u110 110),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),Z4716,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z6596,Z1653,Z1653⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7691 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z404 72),Z3875,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1156,(R Z5191 u124 124),Z1156,Z1156⟩,⟨(R u101 Z1890 101),Z6860,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2895⟩,⟨⟨(R u108 Z606 108),Z4216,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1355,Z5962,Z1355,Z1355⟩,⟨(R Z2141 u44 44),Z7070,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z774 u111 111),Z4496,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1513,(R (R Z6272 u46 46) u110 110),Z1513,Z1513⟩,⟨(R u57 Z2490 57),(R (R Z7386 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z4568,Z806,Z806⟩,⟨(R Z1550 u86 86),(R (R Z6380 u46 46) u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2574,Z7451,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z185 72),Z3719,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1016,Z5079,Z1016,Z1016⟩,⟨Z1763,Z6723,Z1763,Z1763⟩,⟨(R Z2802 u86 86),Z7773,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z480,Z4095,Z480,Z480⟩,⟨Z1199,Z5385,Z1199,Z1199⟩,⟨(R u37 Z1959 37),Z6934,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z673,Z4288,Z673,Z673⟩,⟨(R u91 Z1390 91),Z6053,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R (R Z7139 u46 46) u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4628,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),Z6494,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),Z7519,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z331 72),Z3792,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5131,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨Z1825,Z6781,Z1825,Z1825⟩,Z2832⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨(R u72 Z1235 72),(R Z5677 u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2011,Z6974,Z2011,Z2011⟩,(R u57 Z2949 57)⟩,⟨⟨Z709,Z4398,Z709,Z709⟩,⟨(R u91 Z1422 91),Z6102,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z7242 u46 46) u110 110),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z4682 u124 124),Z924,Z924⟩,⟨(R u128 Z1636 128),(R (R Z6546 u46 46) u110 110),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2686 116),Z7644,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u72 Z392 72),Z3854,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u22 Z1109 22),Z5172,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1857,Z6827,Z1857,Z1857⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z587 u44 44),(R Z4178 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1307,Z5816,Z1307,Z1307⟩,⟨(R u57 Z2074 57),Z7007,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u47 Z737 47),Z4452,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨(R u47 Z2398 47),(R (R Z7314 u46 46) u110 110),(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z4732,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6618,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7703,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1162 21),Z5233,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1894 101),Z6887,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u108 Z611 108),Z4230,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1363 27),Z5986,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2152,Z7079,Z2152,Z2152⟩,(R u57 Z3117 57)⟩,⟨⟨Z778,Z4508,Z778,Z778⟩,⟨(R u22 Z1517 22),Z6307,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u121 Z2529 121),Z7403,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z811 72),Z4584,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1554 27),Z6394,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2580 116),(R (R Z7462 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3762,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1025 116),Z5084,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1787,Z6738,Z1787,Z1787⟩,⟨Z2806,Z7794,Z2806,Z2806⟩⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,⟨(R u22 Z1203 22),Z5389,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6940 u46 46) u110 110),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2936 121)⟩,⟨⟨Z679,Z4298,Z679,Z679⟩,⟨Z1394,Z6058,Z1394,Z1394⟩,⟨(R u108 Z2258 108),(R (R Z7161 u46 46) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z866 65),Z4644,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R (R Z6510 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2626 116),Z7528,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3823,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5136,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6785,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2853⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1246 72),Z5700,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6982,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z719 u110 110),Z4408,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1428 91),Z6126,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),(R (R Z7259 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u86 86),Z4690,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1644,Z6564,Z1644,Z1644⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7654 u46 46) u110 110),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u72 Z396 72),Z3861,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u22 Z1113 22),(R Z5180 u124 124),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6836,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u128 Z2887 128)⟩,⟨⟨(R Z591 u44 44),Z4186,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1331,(R Z5869 u124 124),Z1331,Z1331⟩,⟨(R u121 Z2102 121),(R (R Z7025 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z751,Z4468,Z751,Z751⟩,⟨Z1504,(R (R Z6212 u46 46) u110 110),Z1504,Z1504⟩,⟨(R u47 Z2406 47),Z7354,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3321⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,⟨(R u91 Z982 91),Z5060,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6663 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),Z7730,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1168,Z5305,Z1168,Z1168⟩,⟨(R u101 Z1898 101),Z6898,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z639 u5 5),Z4240,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),Z5996,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2163,Z7110,Z2163,Z2163⟩,(R u121 Z3136 121)⟩,⟨⟨Z784,Z4524,Z784,Z784⟩,⟨Z1527,(R (R Z6328 u46 46) u110 110),Z1527,Z1527⟩,⟨Z2551,Z7426,Z2551,Z2551⟩,Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35789 ok35789)
