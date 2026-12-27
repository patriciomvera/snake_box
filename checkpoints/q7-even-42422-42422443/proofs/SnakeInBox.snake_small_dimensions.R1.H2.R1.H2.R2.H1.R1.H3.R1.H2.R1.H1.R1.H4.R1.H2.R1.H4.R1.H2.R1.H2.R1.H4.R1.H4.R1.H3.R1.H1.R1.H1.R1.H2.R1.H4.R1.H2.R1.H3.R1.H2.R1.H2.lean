import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s29144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021518205829148) (lf 57349) (lf 57349)) (node (lf 11216124835161333678120) (lf 7084333445201925619756) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16711852185) (lf 999880487445102606) (lf 16711852185) (lf 16711852185)) (node (lf 17249018041) (lf 9445795936206219739228) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 1035935129564659776) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261234) (lf 1117018059967430756) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 8191048004439824875540) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023808609)) (node (node (lf 103914386186389) (lf 6420241640352802766872) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657575997) (lf 107764152565808) (lf 8657575997) (lf 8657575997)) (node (lf 8121098343) (lf 8781496940485470027802) (lf 8121098343) (lf 8121098343)) (lf 3211553)) (node (node (lf 11745435815) (lf 9298167905236374257692) (lf 11745435815) (lf 11745435815)) (node (lf 7449862223) (lf 1071938082556772360) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 1071964470836232240) (lf 140203773485287) (lf 140203773485287)) (lf 3277149))) (node (node (node (lf 1597575) (lf 1026927928699289640) (lf 1597575) (lf 1597575)) (node (lf 134702859460773) (lf 9371954891426951331886) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846135515) (lf 882795691481792526) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 117110136316053) (lf 1035944475614822484) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311925) (lf 135802974158856) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 999880487445331988) (lf 17248821469) (lf 17248821469)) (lf 116061638510494949099438144)) (node (node (lf 122608365592731) (lf 7895918118056491204636) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 1062952878165819452) (lf 1613893) (lf 1613893)) (node (lf 13282160192310947151912) (lf 9445723842328297963546) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3326251)) (node (node (lf 11342758052) (lf 7084324430306089467934) (lf 11342758052) (lf 11342758052)) (node (lf 14430134419) (lf 990882084149297160) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 1153052355081388080) (lf 1007699) (lf 1007699)) (lf 3309933))) (node (node (node (lf 13221666949) (lf 1144021519279570988) (lf 13221666949) (lf 13221666949)) (node (lf 1466519) (lf 8486511185782886891584) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 891816085010481166) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067049149)) (node (node (lf 1677910025) (lf 1144037463741677664) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472885) (lf 108863664209934) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8117459186528457113620) (lf 59930162274341) (lf 59930162274341)) (lf 1157563659344150720)) (node (node (lf 1297071879068287000) (lf 9150341751067296202780) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 98531217821735768159698950) (lf 1153030368271532102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 8781496945983028166692) (lf 68727060930661) (lf 68727060930661)) (lf 3195197)) (node (node (lf 33538393350181) (lf 9371954882630858309662) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 999902477677985800) (lf 14832803989) (lf 14832803989)) (node (lf 8389599349) (lf 8781650081564498575420) (lf 8389599349) (lf 8389599349)) (lf 3187075))) (node (node (node (lf 9740205152083657170948) (lf 107214464221236) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953526453) (lf 9371972920119112007752) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 1153030364848504846) (lf 53332690001951) (lf 53332690001951)) (lf 9445872510601273245884)) (node (node (lf 981871590655615122) (lf 5829873772398985314328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 990890334245060628) (lf 4228243487) (lf 4228243487)) (node (lf 6913024071) (lf 7231862351899992031258) (lf 6913024071) (lf 6913024071)) (lf 3293455)) (node (node (lf 88255274414894044227608580) (lf 8265042150715703230492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 876623) (lf 107756703039496) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 8781650068370359042084) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342663)) (node (node (lf 15973343398) (lf 8412616109902717845544) (lf 15973343398) (lf 15973343398)) (node (lf 14967038151) (lf 1062970465587003400) (lf 14967038151) (lf 14967038151)) (node (lf 16980549813) (lf 9445732872617296904260) (lf 16980549813) (lf 16980549813)) (lf 1008913529116033048)))) (node (node (node (node (lf 286727) (lf 954870333990141982) (lf 286727) (lf 286727)) (node (lf 1482931) (lf 9297969755648862617644) (lf 1482931) (lf 1482931)) (node (lf 16711753881) (lf 738675003700232206) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 9445804952201567518828) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029715) (lf 1144021520621748288) (lf 29138736029715) (lf 29138736029715)) (node (lf 1548349) (lf 1144050653250650224) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 738671705970737172) (lf 6510338141) (lf 6510338141)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 783709905562746904) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115624304824) (lf 135802974158896) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121016361) (lf 8191237158922709663770) (lf 8121016361) (lf 8121016361)) (lf 3326241)) (node (node (lf 11745419399) (lf 9298185919634883772444) (lf 11745419399) (lf 11745419399)) (node (lf 1827023) (lf 846761396367736840) (lf 1827023) (lf 1827023)) (node (lf 9372022478413690945710) (lf 1062958370958917680) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3211615))) (node (node (node (lf 873787397950718084) (lf 1135014319756378152) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 1062939679260966926) (lf 14967070875) (lf 14967070875)) (lf 68727329366109)) (node (node (lf 7822230218758660702340) (lf 1144030866671910996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 95507501207548606221221916) (lf 135804584968200) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181475939) (lf 7231970434992514236436) (lf 7181475939) (lf 7181475939)) (lf 141304359002305)) (node (node (lf 122058542669978) (lf 9150296715071022415900) (lf 122058542669978) (lf 122058542669978)) (node (lf 11953940559313576148996) (lf 1153024870713393212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893035) (lf 9445804907121590779930) (lf 893035) (lf 893035)) (lf 3309873)) (node (node (lf 1342104577880981538) (lf 783713204097630238) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12544308438262509879364) (lf 1153011673150554120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 8707746011679214305340) (lf 2007267) (lf 2007267)) (lf 3244399))) (node (node (node (lf 4764803079) (lf 1008901980485607470) (lf 4764803079) (lf 4764803079)) (node (lf 1368215) (lf 9371954901322555981888) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 1071960072789655566) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653533)) (node (node (lf 10268893333) (lf 1135032463510175844) (lf 10268893333) (lf 10268893333)) (node (lf 103915996946589) (lf 129754385448974) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079493) (lf 9445624759837960749076) (lf 134706081079493) (lf 134706081079493)) (lf 3547567)) (node (node (lf 1297089473536032792) (lf 8264925057125391384604) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8486430125394151096454) (lf 1071977669606621276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 8191237164420267802660) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440961)) (node (node (lf 12684992677) (lf 7084324435803647606824) (lf 12684992677) (lf 12684992677)) (node (lf 134705007206597) (lf 891820483057057800) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566565) (lf 9445804925813288452156) (lf 8389566565) (lf 8389566565)) (lf 3416479))) (node (node (node (lf 11544002692) (lf 878307492936286266) (lf 11544002692) (lf 11544002692)) (node (lf 12953526441) (lf 1117002666804641864) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 1153042459476590606) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985967)) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 882803943590625306) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 9445471640749164757018) (lf 131407143526599) (lf 131407143526599)) (lf 3227925)) (node (node (lf 125906229469349) (lf 9298059818845317169180) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188972610) (lf 129749619949576) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574827) (lf 9445804912619148918820) (lf 69826572574827) (lf 69826572574827)) (lf 3260747)) (node (node (lf 62125695688749) (lf 9371846801737359360040) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868629) (lf 1071978764487606280) (lf 16711868629) (lf 16711868629)) (node (lf 991351) (lf 8191345269503022563398) (lf 991351) (lf 991351)) (lf 1116999920173121560)))) (node (node (node (node (lf 548899) (lf 107212987826206) (lf 548899) (lf 548899)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 891797393312530446) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980599003)) (node (node (lf 46732801187861) (lf 109964249923656) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 98417296834568) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 8191093040436098662420) (lf 15101321437) (lf 15101321437)) (lf 70926889525345)) (node (node (lf 14832607389) (lf 9371846792941266337816) (lf 14832607389) (lf 14832607389)) (node (lf 140750441922744) (lf 130853897093168) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584129065) (lf 8117459189826991996954) (lf 7584129065) (lf 7584129065)) (lf 3260709)) (node (node (lf 2751782921) (lf 9298275991627431346204) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 999883785980035080) (lf 16040845519) (lf 16040845519)) (node (lf 8657969263) (lf 1062970465587003440) (lf 8657969263) (lf 8657969263)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 878304193461829676) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123072213014) (lf 9371846808334429126708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 107756703318030) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 5838675991) (lf 117660831318102) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187757) (lf 135805658841096) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 8781496937186935144468) (lf 15504007331) (lf 15504007331)) (lf 141304224751841)) (node (node (lf 6509813789) (lf 7084306414808068325404) (lf 6509813789) (lf 6509813789)) (node (lf 1026937276696404162) (lf 990899676335603763) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726115) (lf 990882084149395492) (lf 15906726115) (lf 15906726115)) (lf 3424565)) (node (node (lf 1342130966965370914) (lf 864777997390446622) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832804051) (lf 120952453464072) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 8707755018878469062716) (lf 2023603) (lf 2023603)) (lf 3359091))) (node (node (node (lf 13355901063) (lf 1135014320159031342) (lf 13355901063) (lf 13355901063)) (node (lf 4362543157) (lf 9298276011418640646208) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 999906875724562446) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664527037)) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084401006900703232156) (lf 140749501890574) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820260036) (lf 9445723839029763080212) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227913)) (node (node (lf 1351717) (lf 8264979100320919928860) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1153043562411065438) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314358828) (lf 8117459195324550135844) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227973)) (node (node (lf 129754989961380) (lf 8412499016312405999656) (lf 129754989961380) (lf 129754989961380)) (node (lf 1761367) (lf 1071964470836232200) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8781541999571487998020) (lf 7852564533) (lf 7852564533)) (lf 3383707))) (node (node (node (lf 1216014783430770703) (lf 107214866874426) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622825) (lf 1117015860944175200) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 1071986461069115406) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099734106302)) (node (node (lf 33537051025429) (lf 6346436649659320827928) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 1112510065246175268) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 990876586591256602) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 9150539909450900865052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 738671705165299720) (lf 1794243) (lf 1794243)) (node (lf 69826572574767) (lf 999902477677985840) (lf 69826572574767) (lf 69826572574767)) (lf 3490133)) (node (node (lf 35737416605737) (lf 8486529186987256873000) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868617) (lf 1153052355081388040) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 8781650087062056714310) (lf 2040055) (lf 2040055)) (lf 878300893853155356)))) (node (node (node (node (lf 1335429) (lf 878307491728326696) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337364) (lf 9371846805035894243374) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 1071941381091704846) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 83418980840616371656237060) (lf 1144024269602144328) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570860077) (lf 135802302988296) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 846758097833033748) (lf 17248821471) (lf 17248821471)) (lf 70926621089857)) (node (node (lf 6375596059) (lf 6641539521041959993372) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 140746079264816) (lf 1614019) (lf 1614019)) (node (lf 8121098313) (lf 9445624763136495632410) (lf 8121098313) (lf 8121098313)) (lf 3195179)) (node (node (lf 3288670217) (lf 7084306415907579953182) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 90163174998024) (lf 5839167571) (lf 5839167571)) (node (lf 7584194609) (lf 1071978764487606320) (lf 7584194609) (lf 7584194609)) (lf 3178861))) (node (node (node (lf 1220741) (lf 1035935128222482476) (lf 1220741) (lf 1220741)) (node (lf 1515671) (lf 900825486107148352) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 129749620228110) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 14429642899) (lf 1035951072684589152) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021037) (lf 12012879886) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 8191237155624174780436) (lf 7852630117) (lf 7852630117)) (lf 1157564759124410592)) (node (node (lf 4362313753) (lf 8264898035527627112476) (lf 4362313753) (lf 4362313753)) (node (lf 1630279) (lf 1062957276212330564) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946594) (lf 1153011673150652452) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3408183)) (node (node (lf 7315267629) (lf 9371846796239801221150) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785941) (lf 140746078683144) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 8707854098070271393852) (lf 1859795) (lf 1859795)) (lf 3252619))) (node (node (node (lf 9740061028098481635332) (lf 954870335466537012) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543145) (lf 9371954905720602493000) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 990900775847247886) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513900345131196)) (node (node (lf 10404369013426366930962) (lf 139651063988336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592315) (lf 1112492471986126868) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 8781713109969049321492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162383)) (node (node (lf 55528894341157) (lf 8265006121918684200988) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 84664140283912) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 8707854084876131860516) (lf 139104127590573) (lf 139104127590573)) (lf 3162439)) (node (node (lf 61026184060943) (lf 8412553059507934543912) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419007622332438) (lf 1062958370958917640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 8781641078763290329156) (lf 16712114389) (lf 16712114389)) (lf 878294296514854936))) (node (node (node (lf 5570256915) (lf 954870336271843392) (lf 5570256915) (lf 5570256915)) (node (lf 4228341787) (lf 9372063005305799114848) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194702) (lf 6936669407425293664276) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841393)) (node (node (lf 6241361941) (lf 8486258962213521129496) (lf 6241361941) (lf 6241361941)) (node (lf 1581121) (lf 103366105989168) (lf 1581121) (lf 1581121)) (node (lf 7584145509) (lf 1153006175592513562) (lf 7584145509) (lf 7584145509)) (lf 3277083)) (node (node (lf 1368103) (lf 9371909845535072895004) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 891794094777597960) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 891820483057057840) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3539287)) (node (node (lf 11215908654132681343016) (lf 9150620980841263448104) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950549) (lf 846758097832804366) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 8707863122861712195676) (lf 2039929) (lf 2039929)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 155653) (lf 878294296917508126) (lf 155653) (lf 155653)) (node (lf 11216124835161333661736) (lf 783720900679024684) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711950537) (lf 1062930883167813646) (lf 16711950537) (lf 16711950537)) (node (lf 1153058410315284664) (lf 8781713150650979549278) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 107215269527616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 1117019159479058534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 8707556838504631844884) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808577)) (node (node (lf 121506572230805) (lf 6641602569237720039448) (lf 121506572230805) (lf 121506572230805)) (node (lf 8657575985) (lf 107760126033968) (lf 8657575985) (lf 8657575985)) (node (lf 7584145481) (lf 9445579727140221845530) (lf 7584145481) (lf 7584145481)) (lf 3244321)) (node (node (lf 15503532199) (lf 9371954881531346681884) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 1153002877057400840) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 1153029265336860720) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3293533))) (node (node (node (lf 1335443) (lf 1035935127954047016) (lf 1335443) (lf 1335443)) (node (lf 134702859460757) (lf 1035923579323858990) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853147) (lf 891802890870751246) (lf 14832853147) (lf 14832853147)) (lf 70926889492573)) (node (node (lf 6641530511650192507012) (lf 116561319690324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311917) (lf 120958292295688) (lf 68723839311917) (lf 68723839311917)) (node (lf 2105569) (lf 1062930883168043028) (lf 2105569) (lf 2105569)) (lf 116061638501487749844697152)) (node (node (lf 104464276209814) (lf 8264852999531353325596) (lf 104464276209814) (lf 104464276209814)) (node (lf 55531042054213) (lf 1112518862949941308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 8707863086577828479002) (lf 1925227) (lf 1925227)) (lf 3178801)) (node (node (lf 12349415590) (lf 8264916051025648255006) (lf 12349415590) (lf 12349415590)) (node (lf 8043744303020015894674) (lf 999889283538255880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 7305793462074738245692) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342701))) (node (node (node (lf 13221798021) (lf 864786790463569966) (lf 13221798021) (lf 13221798021)) (node (lf 1564839) (lf 1008911877164236864) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 990895278289027086) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719085)) (node (node (lf 1677893641) (lf 1035953271707844708) (lf 1677893641) (lf 1677893641)) (node (lf 106115557073053) (lf 120958292295694) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681093) (lf 8191246162823429537812) (lf 130307497681093) (lf 130307497681093)) (lf 3195139)) (node (node (lf 1297089471254331416) (lf 9297915703657241051164) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 127007083520135) (lf 1153057307581481030) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722662957) (lf 9445579732637779984420) (lf 62129722662957) (lf 62129722662957)) (lf 3277117)) (node (node (lf 59926672416805) (lf 6420241649148895789096) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416773) (lf 1062952873400696840) (lf 16443416773) (lf 16443416773)) (node (lf 8121131109) (lf 9445732868219250393148) (lf 8121131109) (lf 8121131109)) (lf 3219847))) (node (node (node (lf 1286277) (lf 1116999922052169780) (lf 1286277) (lf 1286277)) (node (lf 12416622761) (lf 1035937872975020104) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 999920069864292366) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 981886983952629915) (lf 6641530511643681980440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 999897533499818004) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 7305649328194964455450) (lf 7449927751) (lf 7449927751)) (lf 3326223)) (node (node (lf 99517413499043) (lf 8412616103305648078876) (lf 99517413499043) (lf 99517413499043)) (node (lf 745539) (lf 108856348885000) (lf 745539) (lf 745539)) (node (lf 138554371768492) (lf 9445732855025110859812) (lf 138554371768492) (lf 138554371768492)) (lf 3162443)) (node (node (lf 15973466287) (lf 8486403086197690269736) (lf 15973466287) (lf 15973466287)) (node (lf 9076798001593970114710) (lf 1071977664975962120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 8781713136357328388164) (lf 16443547861) (lf 16443547861)) (lf 1026927927625547800)))) (node (node (node (node (lf 548871) (lf 963877533244899358) (lf 548871) (lf 548871)) (node (lf 1532083) (lf 7084387488397454164012) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227720) (lf 84665616777230) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8523833403)) (node (node (lf 29139004497941) (lf 954873085252239432) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026805) (lf 1144052852273938544) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 7231862348601457147924) (lf 8657838175) (lf 8657838175)) (lf 70926889590897)) (node (node (lf 12684861589) (lf 7084360455804573614104) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151800) (lf 135804450734128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912811049) (lf 8707745992987516633114) (lf 6912811049) (lf 6912811049)) (lf 3178789)) (node (node (lf 15503581351) (lf 1035913683719208988) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 882790193923571720) (lf 1958095) (lf 1958095)) (node (lf 7584211053) (lf 1071965570347876400) (lf 7584211053) (lf 7584211053)) (lf 3277151))) (node (node (node (lf 1089541) (lf 1144021519011135528) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759956) (lf 7822284277342989189172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 1071946878649925646) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 1008923977362178134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 95509714830349899919622172) (lf 129754385448968) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023779) (lf 8117414150532183326740) (lf 15504023779) (lf 15504023779)) (lf 141304358969569)) (node (node (lf 122058542669974) (lf 9371657643955939688476) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681115941660810297348) (lf 1153057306910392380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909419) (lf 846766893926055972) (lf 909419) (lf 909419)) (lf 3326257)) (node (node (lf 1342130966160048162) (lf 7084387480700872769566) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12544308438262509879316) (lf 103358119936008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 8781532987974186729532) (lf 2007251) (lf 2007251)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 1035935128356700206) (lf 1543626759) (lf 1543626759)) (node (lf 2023591) (lf 1116998268758130752) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 1153024867290284046) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653501)) (node (node (lf 12416393365) (lf 1144039662764933220) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 135805524606990) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 8191345242015231868948) (lf 134706081079461) (lf 134706081079461)) (lf 3383707)) (node (node (lf 1335331) (lf 7084360458003596869660) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1112519964609069148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 8707745998485074772004) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3547567)) (node (node (lf 130304812884133) (lf 8412490009113151242280) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 990899676335603720) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 8117459212916736180292) (lf 8389566549) (lf 8389566549)) (lf 3441021))) (node (node (node (lf 1215997190170861574) (lf 954870335869190202) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953526425) (lf 1144024264971518024) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1062971565098647566) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985951)) (node (node (lf 1946378261) (lf 702645112269930520) (lf 1946378261) (lf 1946378261)) (node (lf 17114341567) (lf 999897533902471194) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526567) (lf 846761396367917082) (lf 131407143526567) (lf 131407143526567)) (lf 3277077)) (node (node (lf 125906229502117) (lf 9371846795140289593372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 130849265795080) (lf 1695939) (lf 1695939)) (node (lf 62129856929839) (lf 882808885621522480) (lf 62129856929839) (lf 62129856929839)) (lf 3342667)) (node (node (lf 35737416622121) (lf 8412724196293774934056) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 1153043558988234760) (lf 14430150809) (lf 14430150809)) (node (lf 1040503) (lf 8707854103567829532742) (lf 1040503) (lf 1040503)) (lf 1135014318682636312)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999920575774750) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538930286613) (lf 8265006131814288850990) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867118911640) (lf 990876586591076366) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980598971)) (node (node (lf 83417800140907063963435012) (lf 1117002671837872200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504365) (lf 135800692178952) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 8707601874500905631764) (lf 15101321437) (lf 15101321437)) (lf 70926889525313)) (node (node (lf 990895282651873428) (lf 9371954879332323426328) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 135805658841136) (lf 140750441906360) (lf 140750441906360)) (node (lf 8121000009) (lf 8191246166121964421146) (lf 8121000009) (lf 8121000009)) (lf 3309861)) (node (node (lf 26940786647049) (lf 6346436652957855711262) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695945) (lf 1062934181702746120) (lf 1695945) (lf 1695945)) (node (lf 7584210993) (lf 1071977664975962160) (lf 7584210993) (lf 7584210993)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 878307491996762156) (lf 2483200005) (lf 2483200005)) (node (lf 1515699) (lf 7379562422871689527354) (lf 1515699) (lf 1515699)) (node (lf 68725987057755) (lf 108856349163534) (lf 68725987057755) (lf 68725987057755)) (lf 114852565098911132447113276)) (node (node (lf 5838725143) (lf 1135024766928781398) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187741) (lf 98416222961678) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 9445579723841686962196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751809)) (node (node (lf 4362330137) (lf 7379454319987958022172) (lf 4362330137) (lf 4362330137)) (node (lf 954873085387358340) (lf 990899682174271556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846266603) (lf 999889283538354212) (lf 16846266603) (lf 16846266603)) (lf 3506485)) (node (node (lf 1417261) (lf 9371810767442782191646) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 122052099309576) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 8781541995173441486908) (lf 2056419) (lf 2056419)) (lf 3391859))) (node (node (node (lf 13356032135) (lf 1144021519413788718) (lf 13356032135) (lf 13356032135)) (node (lf 3825639465) (lf 9372062987713613070400) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 1062957271447273486) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664395965)) (node (node (lf 10404224882845128286226) (lf 1144040762276560998) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9298023808194401697948) (lf 140754065293326) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 8707863083279293595668) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260681)) (node (node (lf 29140078370853) (lf 9297996768450533867548) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528713) (lf 1153057309192093790) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639781) (lf 8191246171619522560036) (lf 139104127639781) (lf 139104127639781)) (lf 3260741)) (node (node (lf 1433647) (lf 783718701655769128) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1153029265336860680) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 9445624786226239815748) (lf 7852433461) (lf 7852433461)) (lf 3441023))) (node (node (node (lf 9961593105864873598982) (lf 1116999922454822970) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622809) (lf 1135030259722092640) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1153051255569743886) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 51129237069845) (lf 6420223625954293252120) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 999897534573559844) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 999883785980215322) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 8265105201110486532124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 81367081844744) (lf 1925315) (lf 1925315)) (node (lf 69826438324327) (lf 1062952873400696880) (lf 69826438324327) (lf 69826438324327)) (lf 3539285)) (node (node (lf 62125695672361) (lf 1026913081534218280) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430052505) (lf 693635708220506126) (lf 14430052505) (lf 14430052505)) (node (lf 2089207) (lf 8781713137456840015942) (lf 2089207) (lf 2089207)) (lf 878304192388087836)))) (node (node (node (node (lf 1597573) (lf 900827139132686376) (lf 1597573) (lf 1597573)) (node (lf 93091568007182266614972436) (lf 1008901981559586862) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 1153006175592333326) (lf 6376087579) (lf 6376087579)) (lf 16846250171)) (node (node (lf 99516071190675) (lf 963886881576763476) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860061) (lf 107764152565768) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821471) (lf 882786895388868628) (lf 17248821471) (lf 17248821471)) (lf 70926620958785)) (node (node (lf 2080563215) (lf 6862900449926877265948) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 140754065293360) (lf 1630403) (lf 1630403)) (node (lf 8121098281) (lf 8191345245313766752282) (lf 8121098281) (lf 8121098281)) (lf 3244331)) (node (node (lf 3825541129) (lf 8412471989217083588638) (lf 3825541129) (lf 3825541129)) (node (lf 14430150867) (lf 846766893925957640) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186161) (lf 1153043558988234800) (lf 70926084186161) (lf 70926084186161)) (lf 3195245))) (node (node (node (lf 1351813) (lf 107213927350316) (lf 1351813) (lf 1351813)) (node (lf 2023609) (lf 9298059838636526469184) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 130849266073614) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768189)) (node (node (lf 10671546503) (lf 123158389456992) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021021) (lf 16576282638) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 8707745989688981749780) (lf 7315693637) (lf 7315693637)) (lf 1157564759124410560)) (node (node (lf 6509797401) (lf 8412471988117571960860) (lf 6509797401) (lf 6509797401)) (node (lf 56630687899719) (lf 1071964470836232243) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 7231970443788607258660) (lf 1941613) (lf 1941613)) (lf 3424567)) (node (node (lf 4094009381) (lf 8412724190796216795166) (lf 4094009381) (lf 4094009381)) (node (lf 117112149942421) (lf 882808885621522440) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 8781641074365243818044) (lf 1859763) (lf 1859763)) (lf 3408249))) (node (node (node (lf 9740205143286557491204) (lf 1008913530995081268) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362543129) (lf 8486529204579442917448) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 999907975236206606) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 10404369013426501148690) (lf 1135043458626453624) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341807) (lf 882803943187972116) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820014244) (lf 9445795896623801139220) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 8412580074508629049372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646791) (lf 90162369511432) (lf 1646791) (lf 1646791)) (node (lf 138554371817700) (lf 8781641061171104284708) (lf 138554371817700) (lf 138554371817700)) (lf 3211591)) (node (node (lf 7449468943) (lf 8265006128515753967656) (lf 7449468943) (lf 7449468943)) (node (lf 14967038163) (lf 1071965570347876360) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 9445723865418042146884) (lf 16712114357) (lf 16712114357)) (lf 878300893584719896))) (node (node (node (lf 10403094675) (lf 963877535526600768) (lf 10403094675) (lf 10403094675)) (node (lf 8254873627) (lf 9372081019704308629600) (lf 8254873627) (lf 8254873627)) (node (lf 8265145767599913156766) (lf 7231817312605183361044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841377)) (node (node (lf 6241624093) (lf 756688307798474776) (lf 6241624093) (lf 6241624093)) (node (lf 4362575929) (lf 103362079457328) (lf 4362575929) (lf 4362575929)) (node (lf 8121016421) (lf 7231970438291049119770) (lf 8121016421) (lf 8121016421)) (lf 3293467)) (node (node (lf 3154452519) (lf 8412724189696705167388) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 990873288056143880) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 990899676335603760) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178845)) (node (node (lf 91882494649641645491191848) (lf 1116985074618597416) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101239449) (lf 882786895388639246) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 8781650099156684619868) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212853608476))))) (node (node (node (node (node (lf 286725) (lf 783713201077731358) (lf 286725) (lf 286725)) (node (lf 434227) (lf 6862999537914772619308) (lf 434227) (lf 434227)) (node (lf 15101141145) (lf 1071938082556772366) (lf 15101141145) (lf 15101141145)) (node (lf 2056315) (lf 9445795937305731367006) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450842) (lf 1144040757645934694) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 8781343814799604269076) (lf 1843297) (lf 1843297)) (lf 70927023743073)) (node (node (lf 12684861595) (lf 774702706307989528) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288241712) (lf 135802839924784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584145449) (lf 7305793443383040573466) (lf 7584145449) (lf 7584145449)) (lf 3277089)) (node (node (lf 11745419427) (lf 1026906484464451612) (lf 11745419427) (lf 11745419427)) (node (lf 7449731087) (lf 738675003700232200) (lf 7449731087) (lf 7449731087)) (node (lf 1076488969238724782) (lf 990900775847247920) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342685))) (node (node (node (lf 1597587) (lf 107213658914856) (lf 1597587) (lf 1597587)) (node (lf 134702322458773) (lf 7084387492795500675124) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 990882084149297166) (lf 14967070931) (lf 14967070931)) (lf 70926889492541)) (node (node (lf 7822122132367603810436) (lf 1117009268907638868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570810925) (lf 135804450734088) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1071938082557001748) (lf 1859683) (lf 1859683)) (lf 141304359002361)) (node (node (lf 122056462254230) (lf 8412426952121298173980) (lf 122056462254230) (lf 122056462254230)) (node (lf 11953940565910847266882) (lf 1071960077420576828) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 8781650062872800903194) (lf 7449976939) (lf 7449976939)) (lf 3211569)) (node (node (lf 12349415588) (lf 7084333437505344225310) (lf 12349415588) (lf 12349415588)) (node (lf 1744981) (lf 1062939679260966920) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8117450201319434911804) (lf 2023669) (lf 2023669)) (lf 3162479))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 1564823) (lf 9150593972437638709312) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 999902477677985806) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719069)) (node (node (lf 3825410057) (lf 125357412712548) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472877) (lf 135804450734094) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 8707754996888236507156) (lf 130307497681061) (lf 130307497681061)) (lf 3227907)) (node (node (lf 1297089473536049180) (lf 6420241642551826022428) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8486466157489772093634) (lf 999920075568562268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 7305793448880598712356) (lf 68727060930605) (lf 68727060930605)) (lf 3326269)) (node (node (lf 59927477755949) (lf 6641602578033813061672) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295802005) (lf 1071960072789655560) (lf 14295802005) (lf 14295802005)) (node (lf 8121131093) (lf 8781713131959281877052) (lf 8121131093) (lf 8121131093)) (lf 3375485))) (node (node (node (lf 1417349) (lf 1135014320561684532) (lf 1417349) (lf 1417349)) (node (lf 12416622745) (lf 9150620998433449492552) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 1062970465587003406) (lf 52232909938719) (lf 52232909938719)) (lf 70927023726687)) (node (node (lf 981886983818403986) (lf 6862891440528599253016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 98416625844250) (lf 12953575611) (lf 12953575611)) (node (lf 7449927719) (lf 8707601877799440515098) (lf 7449927719) (lf 7449927719)) (lf 3178773)) (node (node (lf 99517413531813) (lf 8486403079600620503068) (lf 99517413531813) (lf 99517413531813)) (node (lf 876611) (lf 120952453185544) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 130854635823270) (lf 900812291967615016) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101255893) (lf 1153042459476590600) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 9445795923012080205892) (lf 16443547829) (lf 16443547829)) (lf 1035935126880305176)))) (node (node (node (node (lf 286739) (lf 1008893184392585246) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 9297996777246626889772) (lf 1466531) (lf 1466531)) (node (lf 1008923978503880856) (lf 846761396367736846) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114833147)) (node (node (lf 46731190542357) (lf 1026930679290298440) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026797) (lf 12012601352) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 7305649324896429572116) (lf 8657838173) (lf 8657838173)) (lf 70926889590881)) (node (node (lf 14832345237) (lf 7822284261949826400280) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231151800) (lf 135804584968240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121098341) (lf 8781532969282489057306) (lf 8121098341) (lf 8121098341)) (lf 3195173)) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 891797393312530440) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202605) (lf 1153030364848504880) (lf 70926084202605) (lf 70926084202605)) (lf 3293535))) (node (node (node (lf 1409359877) (lf 783720897659125804) (lf 1409359877) (lf 1409359877)) (node (lf 9002839869819446395028) (lf 8486367063997741006900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 1153011673150554126) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 7822230220957885309060) (lf 1026938375871692886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 95509714830349899516968988) (lf 135805524606984) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772459235) (lf 8191201126827155750932) (lf 15772459235) (lf 15772459235)) (lf 141304358969537)) (node (node (lf 2080612377) (lf 6420223628153316507676) (lf 2080612377) (lf 2080612377)) (node (lf 11953940565910645915652) (lf 891820483057057843) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876643) (lf 882795691481890852) (lf 876643) (lf 876643)) (lf 3375413)) (node (node (lf 1342130966965370924) (lf 8264979101420431556638) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12544308434414017740820) (lf 107756703318024) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 9445615774628938547260) (lf 2007219) (lf 2007219)) (lf 3309935))) (node (node (node (lf 2617368583) (lf 95665028358190) (lf 2617368583) (lf 2617368583)) (node (lf 2023575) (lf 1135012667536048192) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 891820483057057806) (lf 139103322218653) (lf 139103322218653)) (lf 141304224522429)) (node (node (lf 101165338640532) (lf 126456924340326) (lf 101165338640532) (lf 101165338640532)) (node (lf 139100905971869) (lf 130853897093134) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497435301) (lf 8707854076080038838292) (lf 130307497435301) (lf 130307497435301)) (lf 3178761)) (node (node (lf 303139) (lf 8264952078723155656732) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1062971569863491678) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 8781532974780047196196) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178821)) (node (node (lf 15906218149) (lf 7379481348182792060968) (lf 15906218149) (lf 15906218149)) (node (lf 134705007206549) (lf 999906875724562440) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 8191246189211708604484) (lf 8389566517) (lf 8389566517)) (lf 3506557))) (node (node (node (lf 1216014782356905990) (lf 1008913531397734458) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711688377) (lf 9372081006510169096264) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1071978764487606286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358887647)) (node (node (lf 4093878299) (lf 7084261376612771282968) (lf 4093878299) (lf 4093878299)) (node (lf 12819325103) (lf 98417296932900) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 882790193923751962) (lf 127008828350631) (lf 127008828350631)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 8412670146501176623132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 140746078404616) (lf 1794255) (lf 1794255)) (node (lf 69826572574823) (lf 891816085010481200) (lf 69826572574823) (lf 69826572574823)) (lf 3375445)) (node (node (lf 62125695688745) (lf 1008898683024703528) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950551) (lf 1071986461069115400) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 8781641079862801956934) (lf 974951) (lf 974951)) (lf 1144021517937393688)))) (node (node (node (node (lf 1106053) (lf 1135014319085289502) (lf 1106053) (lf 1106053)) (node (lf 33538661720085) (lf 864786793483468846) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 999883785980035086) (lf 1794139) (lf 1794139)) (lf 17114816747)) (node (node (lf 83418980732527781374738436) (lf 1135017070347386952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504349) (lf 12012879880) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 8781388850795878055956) (lf 141302345490653) (lf 141302345490653)) (lf 70926889394241)) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 140746078707760) (lf 565315) (lf 565315)) (node (lf 8120999977) (lf 8707755000186771390490) (lf 8120999977) (lf 8120999977)) (lf 3326245)) (node (node (lf 3288670245) (lf 6420223629252828135454) (lf 3288670245) (lf 3288670245)) (node (lf 1843401) (lf 1071941381091704840) (lf 1843401) (lf 1843401)) (node (lf 70926084202545) (lf 1153042459476590640) (lf 70926084202545) (lf 70926084202545)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 954870334929666092) (lf 4630683653) (lf 4630683653)) (node (lf 1564857) (lf 9298023806540972556346) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 120952453464078) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 10671562903) (lf 1144031966183538774) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665325) (lf 135799618306062) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 6509813785) (lf 7822176177757792567324) (lf 6509813785) (lf 6509813785)) (node (lf 1026930679425286276) (lf 999906881429028932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943843) (lf 1062939679261065252) (lf 16040943843) (lf 16040943843)) (lf 3522869)) (node (node (lf 3288703013) (lf 8265042151815214858270) (lf 3288703013) (lf 3288703013)) (node (lf 14295916693) (lf 129749620228104) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 9445624781828193304636) (lf 2056403) (lf 2056403)) (lf 3424627))) (node (node (node (lf 108862792450183) (lf 878304193998700596) (lf 108862792450183) (lf 108862792450183)) (node (lf 3825639449) (lf 9371900862525073948744) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 1071964470836232206) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104127525053)) (node (node (lf 10404368998033204142098) (lf 136352529055856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298010295745849426076) (lf 98416223191060) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1062975421309026468) (lf 8781650059574266019860) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293449)) (node (node (lf 55528357437477) (lf 7379562406379015110684) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899512329) (lf 1153057310265835630) (lf 4899512329) (lf 4899512329)) (node (lf 130307900350637) (lf 8707755005684329529380) (lf 130307900350637) (lf 130307900350637)) (lf 3293509)) (node (node (lf 3288719375) (lf 8412526037910170271784) (lf 3288719375) (lf 3288719375)) (node (lf 52232641372183) (lf 990900775847247880) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 8191345268403510935620) (lf 16980582645) (lf 16980582645)) (lf 3309953))) (node (node (node (lf 1204243) (lf 1144021520219095098) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1144037459111051360) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 6051225691885624573972) (lf 140202699612375) (lf 140202699612375)) (lf 2105473)) (node (node (lf 51131384569883) (lf 7084306412609045069848) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 1062947929356861476) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 1062934181702926362) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195163)) (node (node (lf 8412526040113556504708) (lf 8412679153700431380508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 846758097832804360) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 1071960072789655600) (lf 69826438324271) (lf 69826438324271)) (lf 3359063)) (node (node (lf 62126769446957) (lf 9150611973642008690728) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711868569) (lf 738671705165299726) (lf 16711868569) (lf 16711868569)) (node (lf 2023655) (lf 9445795924111591833670) (lf 2023655) (lf 2023655)) (lf 878307490923020316)))) (node (node (node (node (lf 1204359) (lf 963877533915988008) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 9150593962542034059310) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087323) (lf 90163174998030) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 99516339658901) (lf 1008922877850550356) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738221977645) (lf 135802839924744) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843421) (lf 891794094777827348) (lf 1843421) (lf 1843421)) (lf 70926084087873)) (node (node (lf 6375596047) (lf 7084261378811794538524) (lf 6375596047) (lf 6375596047)) (node (lf 1728707) (lf 882808893070671932) (lf 1728707) (lf 1728707)) (node (lf 7583899689) (lf 8707854079378573721626) (lf 7583899689) (lf 7583899689)) (lf 3260715)) (node (node (lf 101166412513444) (lf 756691606333358110) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698586323) (lf 882795691481792520) (lf 14698586323) (lf 14698586323)) (node (lf 8657969201) (lf 1071986461069115440) (lf 8657969201) (lf 8657969201)) (lf 3244397))) (node (node (node (lf 1613957) (lf 1116999921515298860) (lf 1613957) (lf 1613957)) (node (lf 1564851) (lf 9371846814931498893376) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 140746078683150) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 1117015865977405536) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138605) (lf 107764152565774) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315693605) (lf 8781532965983954173972) (lf 7315693605) (lf 7315693605)) (lf 1157564759124213952)) (node (node (lf 6510092317) (lf 8486258964412544385052) (lf 6510092317) (lf 6510092317)) (node (lf 98530627489893313900199942) (lf 1071964475467087940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930565189677) (lf 7305757420083579682852) (lf 59930565189677) (lf 59930565189677)) (lf 3522871)) (node (node (lf 7315234853) (lf 8486511167091189219358) (lf 7315234853) (lf 7315234853)) (node (lf 14832804037) (lf 891816085010481160) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 9445723861019995635772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3449251))) (node (node (node (lf 9740205152082650513412) (lf 1026927929504596020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8120639529) (lf 1026930673720262728) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701915) (lf 1062958370958917646) (lf 69825498701915) (lf 69825498701915)) (lf 9445872513899808129212)) (node (node (lf 102815008792731) (lf 1144050657881211000) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1112496870032703508) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 9445804903823055896596) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 9298023790048298139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646789) (lf 3221340168) (lf 1646789) (lf 1646789)) (node (lf 130307833233580) (lf 9445723847825856102436) (lf 130307833233580) (lf 130307833233580)) (lf 3227975)) (node (node (lf 12752117926) (lf 8412580081105698816040) (lf 12752117926) (lf 12752117926)) (node (lf 14430134471) (lf 1153030364848504840) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 8707863109667572662340) (lf 16980549861) (lf 16980549861)) (lf 878307490654584856))) (node (node (node (lf 14161191059) (lf 1008913531800387648) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 1035953266137808996) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 7305604288900155785236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023841345)) (node (node (lf 51131384569877) (lf 9150341748868272947224) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575921) (lf 135802302988336) (lf 4362575921) (lf 4362575921)) (node (lf 6913040457) (lf 8191201130125690634266) (lf 6913040457) (lf 6913040457)) (lf 3326235)) (node (node (lf 6912548903) (lf 1008892085954936860) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 999880487445102600) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 999906875724562480) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195229)) (node (node (lf 11216124826914795126824) (lf 1144006672785473576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711852233) (lf 891794094777597966) (lf 16711852233) (lf 16711852233)) (node (lf 17249018101) (lf 9445732885811436437596) (lf 17249018101) (lf 17249018101)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 155655) (lf 878300893987373086) (lf 155655) (lf 155655)) (node (lf 483379) (lf 7084360466799689891884) (lf 483379) (lf 483379)) (node (lf 16711950489) (lf 1153002877057400846) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 9445804944504986124382) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496403) (lf 1135014321366990912) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998078618) (lf 1135043453861691504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 9445426601454356086804) (lf 70925010329693) (lf 70925010329693)) (lf 70927023743041)) (node (node (lf 14832345243) (lf 8264925054926368129048) (lf 14832345243) (lf 14832345243)) (node (lf 141300197728441) (lf 108863664209968) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121016393) (lf 8117450182627737239578) (lf 8121016393) (lf 8121016393)) (lf 3293473)) (node (node (lf 15503515811) (lf 9150611967044938924060) (lf 15503515811) (lf 15503515811)) (node (lf 1695943) (lf 84665616777224) (lf 1695943) (lf 1695943)) (node (lf 1144045712696787118) (lf 999907975236206640) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3162463))) (node (node (node (lf 1597603) (lf 1116999921246863400) (lf 1597603) (lf 1597603)) (node (lf 6936804533563976614036) (lf 9297996781644673400884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 999889283538255886) (lf 16846151899) (lf 16846151899)) (lf 70926889361469)) (node (node (lf 7822230220957885309074) (lf 1135023667417153620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723570810909) (lf 122057803939848) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 1153002877057630228) (lf 6913040483) (lf 6913040483)) (lf 141304359002337)) (node (node (lf 999903581552459926) (lf 711654510547943452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868501719538221060) (lf 1112519962461585468) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 9445732849527552720922) (lf 8255283307) (lf 8255283307)) (lf 3244337)) (node (node (lf 3959808045) (lf 8264925058224903012382) (lf 3959808045) (lf 3959808045)) (node (lf 51132995510293) (lf 1071946878649925640) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 8191237177614407335996) (lf 2056437) (lf 2056437)) (lf 3211631))) (node (node (node (lf 1006706695) (lf 954870335063883822) (lf 1006706695) (lf 1006706695)) (node (lf 2023615) (lf 9298167925027583557696) (lf 2023615) (lf 2023615)) (node (lf 139103053766813) (lf 1062952873400696846) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719037)) (node (node (lf 10330428896601853558792) (lf 1117018065000661092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472861) (lf 122057803939854) (lf 139101174472861) (lf 139101174472861)) (node (lf 125909316706469) (lf 8781541973183208931348) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 1297089473536049176) (lf 7084333436405832597532) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 7896134315035445444742) (lf 1112511168515915868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 8117450188125295378468) (lf 68726792429613) (lf 68726792429613)) (lf 3350935)) (node (node (lf 59927477723173) (lf 6862963506918730334248) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416725) (lf 1153024867290284040) (lf 16443416725) (lf 16443416725)) (node (lf 8121131061) (lf 9445795918614033694780) (lf 8121131061) (lf 8121131061)) (lf 3391869))) (node (node (node (lf 1417373) (lf 1144021519816441908) (lf 1417373) (lf 1417373)) (node (lf 16711622837) (lf 9371981927318366765128) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 1071977664975962126) (lf 69825364451359) (lf 69825364451359)) (lf 115457138711704186634747966)) (node (node (lf 981886983952621714) (lf 7084252369413516525592) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575599) (lf 135800021188634) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 8781388854094412939290) (lf 6912794663) (lf 6912794663)) (lf 3195157)) (node (node (lf 125905692598437) (lf 9150485866255372320796) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 122052099031048) (lf 876635) (lf 876635)) (node (lf 62129856929895) (lf 9445795905419894161444) (lf 62129856929895) (lf 62129856929895)) (lf 3244363)) (node (node (lf 26941189365801) (lf 9150485872852442087464) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 1062971565098647560) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 9445804930211334963268) (lf 16443416757) (lf 16443416757)) (lf 107212585173016)))) (node (node (node (node (lf 548883) (lf 1008913529518686238) (lf 548883) (lf 548883)) (node (lf 1466515) (lf 9298023798844391161900) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 882790193923571726) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599019)) (node (node (lf 46732801155093) (lf 1035937878545055816) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026781) (lf 16576004104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585337444088922204) (lf 8117306064141126238228) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70926889590849)) (node (node (lf 121508719730837) (lf 8265006119719660945432) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441922748) (lf 129754385449008) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584129097) (lf 9445615755937240875034) (lf 7584129097) (lf 7584129097)) (lf 3227941)) (node (node (lf 1384489) (lf 1116978477548830748) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 990876586591076360) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 999920069864292400) (lf 62129856946225) (lf 62129856946225)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 878300894926897196) (lf 2483101701) (lf 2483101701)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 103358119936014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 2080579607) (lf 1035945575126450262) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187765) (lf 130853897093128) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772475619) (lf 8707709960891962720276) (lf 15772475619) (lf 15772475619)) (lf 141304358772929)) (node (node (lf 4362330141) (lf 6862945485923151052828) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 1112497972765573188) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960235) (lf 891802890870849572) (lf 16040960235) (lf 16040960235)) (lf 3391797)) (node (node (lf 1342130966965354530) (lf 8265006123018195828766) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12544308438262509764628) (lf 108856349163528) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 8191246184813662093372) (lf 2056439) (lf 2056439)) (lf 3342703))) (node (node (node (lf 4764852231) (lf 107214061568046) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361316282518) (lf 1144019866925006912) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 990899676335603726) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069)) (node (node (lf 1269787) (lf 1117019164512288870) (lf 1269787) (lf 1269787)) (node (lf 139100905906333) (lf 135805658841102) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705543946405) (lf 8781641052375011262484) (lf 134705543946405) (lf 134705543946405)) (lf 3211529)) (node (node (lf 15235063971) (lf 7084387479601361141788) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 1112518865231642718) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845590572) (lf 9445615761434799013924) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195205)) (node (node (lf 15906349229) (lf 8264925063722461151272) (lf 15906349229) (lf 15906349229)) (node (lf 9003002017000365523092) (lf 1062957271447273480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 8707755023276515573828) (lf 7852564565) (lf 7852564565)) (lf 3539325))) (node (node (node (lf 1216014783430647814) (lf 1035935129162006586) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524441) (lf 1026943867859796064) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 1153043558988234766) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445881521099734106334)) (node (node (lf 6241361947) (lf 8264852997332330070040) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 882803944261713956) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 891797393312710682) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375385)) (node (node (lf 8412526040113757855906) (lf 954848890426392604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 693635708220506120) (lf 1925327) (lf 1925327)) (node (lf 62129856897071) (lf 990895278289027120) (lf 62129856897071) (lf 62129856897071)) (lf 3391829)) (node (node (lf 62126769446959) (lf 9298167911833444024360) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101255833) (lf 1153051255569743880) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 9445723866517553774662) (lf 974935) (lf 974935)) (lf 711654507528044572)))) (node (node (node (node (lf 1204357) (lf 1144021518340046878) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337380) (lf 8265042160611307880494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 1062934181702746126) (lf 6376104027) (lf 6376104027)) (lf 17114816731)) (node (node (lf 83418980840616371656237074) (lf 1144024264971190339) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723570860085) (lf 103366105989128) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 9445471637450629873684) (lf 1843423) (lf 1843423)) (lf 70926621089889)) (node (node (lf 2080595983) (lf 6420178592157042720796) (lf 2080595983) (lf 2080595983)) (node (lf 581699) (lf 140749501890608) (lf 581699) (lf 581699)) (node (lf 6778593321) (lf 8781541976481743814682) (lf 6778593321) (lf 6778593321)) (lf 3162411)) (node (node (lf 2751766537) (lf 6862945487022662680606) (lf 2751766537) (lf 2751766537)) (node (lf 15034073288) (lf 1153006175592333320) (lf 15034073288) (lf 15034073288)) (node (lf 8657969261) (lf 1062971565098647600) (lf 8657969261) (lf 8657969261)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 1026927928967725100) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9371846811632964010042) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 122052099309582) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237)) (node (node (lf 10671546515) (lf 1026943873429831776) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021045) (lf 98416625664014) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778806341) (lf 8117450179329202356244) (lf 6778806341) (lf 6778806341)) (lf 141303956119745)) (node (node (lf 6510092319) (lf 7895963154052764991516) (lf 6510092319) (lf 6510092319)) (node (lf 1026937276495052932) (lf 1112511166905303108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846282987) (lf 1071946878650023972) (lf 16846282987) (lf 16846282987)) (lf 3359031)) (node (node (lf 4094042157) (lf 900806794409476126) (lf 4094042157) (lf 4094042157)) (node (lf 121510330785989) (lf 130849266073608) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 8191345264005464424508) (lf 2056371) (lf 2056371)) (lf 3539315))) (node (node (node (lf 40134926082057) (lf 878307492533633076) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639541) (lf 9371909869724328706120) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 1153029265336860686) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345131228)) (node (node (lf 10404369013426501156891) (lf 138551552344176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808193998979228) (lf 135799618535444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099004218327990436) (lf 9445732846229017837588) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326217)) (node (node (lf 55528894308389) (lf 7822284264148849655836) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 81365202747400) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 8191345250811324891172) (lf 139104127639725) (lf 139104127639725)) (lf 3342661)) (node (node (lf 7449485359) (lf 7084387486198430908456) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 999907975236206600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 8707854102468317904964) (lf 16712114405) (lf 16712114405)) (lf 878287699444989976))) (node (node (node (lf 1812111379) (lf 900827140743299136) (lf 1812111379) (lf 1812111379)) (node (lf 4094124059) (lf 9298276029010826690656) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 693635709696950292) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841401)) (node (node (lf 4093878293) (lf 8264898033328603856920) (lf 4093878293) (lf 4093878293)) (node (lf 17114325151) (lf 1153019921904435236) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 1071941381091885082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244315)) (node (node (lf 8412526040113757855876) (lf 9150548916650155622428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491869890) (lf 882786895388639240) (lf 128657491869890) (lf 128657491869890)) (node (lf 69826438291503) (lf 1153024867290284080) (lf 69826438291503) (lf 69826438291503)) (lf 3408215)) (node (node (lf 62126769446953) (lf 1035920280788975656) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239497) (lf 81367081844750) (lf 15101239497) (lf 15101239497)) (node (lf 2023639) (lf 9445804931310846591046) (lf 2023639) (lf 2023639)) (lf 954870333855924252)))) (node (node (node (node (lf 1335431) (lf 1008913530189774888) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 9298167915131978907694) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853203) (lf 846766893925957646) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 99516071190661) (lf 1026937276360065108) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738221977629) (lf 108863664209928) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 990873288056373268) (lf 17248821469) (lf 17248821469)) (lf 116061638510497148122693696)) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 1859779) (lf 1112496872717058108) (lf 1859779) (lf 1859779)) (node (lf 8120770601) (lf 8781641055673546145818) (lf 8120770601) (lf 8120770601)) (lf 3309867)) (node (node (lf 101166412513444) (lf 6420241643651337650206) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698602707) (lf 891802890870751240) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 1153051255569743920) (lf 1007733) (lf 1007733)) (lf 3260781))) (node (node (node (lf 11074183301) (lf 1135014320024813612) (lf 11074183301) (lf 11074183301)) (node (lf 1466535) (lf 8412724209487914467392) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 882808885621522446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180221)) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 135802839924750) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778560549) (lf 9445615752638705991700) (lf 6778560549) (lf 6778560549)) (lf 1157564758855778496)) (node (node (lf 6510092313) (lf 756690506821730332) (lf 6510092313) (lf 6510092313)) (node (lf 98531217785703672605851654) (lf 1112519962998456388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478765) (lf 8191201135623248773156) (lf 68726792478765) (lf 68726792478765)) (lf 3178813)) (node (node (lf 7315365933) (lf 1008893185466564638) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 990895278289027080) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 8707863105269526151228) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 9740205152083657170950) (lf 1035935128759353396) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8120639513) (lf 9150611991234194735176) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 1071965570347876366) (lf 69825498701911) (lf 69825498701911)) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 1144052856904466556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 891811142442729492) (lf 8523341883) (lf 8523341883)) (node (lf 7449927779) (lf 738675004505620506) (lf 7449927779) (lf 7449927779)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 7822320292945868685340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 745551) (lf 103358119657480) (lf 745551) (lf 745551)) (node (lf 138554371817644) (lf 8707863092075386617892) (lf 138554371817644) (lf 138554371817644)) (lf 3293511)) (node (node (lf 130854635823270) (lf 864783494948585512) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134423) (lf 999920069864292360) (lf 14430134423) (lf 14430134423)) (node (lf 16980549845) (lf 8781650085962545086532) (lf 16980549845) (lf 16980549845)) (lf 954870333587488792))) (node (node (node (lf 14161207443) (lf 1026927930309902400) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 9150621013826612281444) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 8117261028144852451348) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808625)) (node (node (lf 10537361557) (lf 9371702677753190219800) (lf 10537361557) (lf 10537361557)) (node (lf 70922862567473) (lf 107756703342640) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040425) (lf 8707709964190497603610) (lf 6913040425) (lf 6913040425)) (lf 3178785)) (node (node (lf 6912598055) (lf 9150593952646429409308) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 1062930883167813640) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332299202606) (lf 1062957271447273520) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244381)) (node (node (lf 11216124835161333678124) (lf 6862972516317008347180) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295834777) (lf 990873288056143886) (lf 14295834777) (lf 14295834777)) (node (lf 16712114361) (lf 8781713149551467921500) (lf 16712114361) (lf 16712114361)) (lf 1135014318951071772))))))
set_option maxRecDepth 524288 in
private def p29144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c62fa84f0868f0c6c1a344b3863e12ca198c31906610cde18c8336866b0c6419a43e38bee0f8a2d8c5b11db51eae18c8eca89eb0c6427a478b8f561e2a7b6c74f0d9d3dae1c783769eb310847ac4e9d871a3a727b4c36d08a51eb63c787ac9ecf19942be4f6586523d8e72d854a8daf1d1c36b4f618bba1962199c319077a010c1994f5f86be3b9e31584408d7f126435f4e2d8462168c716873882ef0d7c773416f82ee00640b74f5d84c209ac0514f5b873a10ba7acc41f0b791bce37987c11eaf1bfc0a2474b8e3e1bea39ec2310e961cf2782c6bd1e0a1afa37ac7c30de93d5613483089ea7110473fc1490efb39fc3be4f5186320cca7a7c19900bd3d360b381a09e970c741bb4f49892e0e5a7a3c31900860cd27a2cda50c4636b2141c20b05053d0e43e88890d0222123c0c7810f561d4a7a0c61704fd3cfe315854c9e4b09ac79280cc9e7b10a40914f3b891a110279cc48d148d3cde2de8f13063e0dda79ac70502813cce37980950f821b9272ac2fd03fd1e6e3cd87c31ca91cae3a3872a87370e6c2de4ead89223ab2798c19900b13cbe0cc8e368f671ecc2d14f2d9dbe2572795c0d9001a06ba794c03901fe01ec0554f279c321cfa778c0ed1de128e61ca8a388dcf025436780618f861b9a02fc0610002017a792c24506113c8e10186d18da21ee43934eeb808e3baa374c7b90dd13c8637987c10e990a0610582809e3f030c7798f1d82823c6e37987c10dfd3c6613b891a9dd319b47744f17893e1152384c7470e113c561bb8f138a6e14d42de4f1185fa0512773cee704ee1c7432380d68edf01dc13b80d88de31bc43b74f0f83aa01aa786c1b90a993c2e03b80929e1300941bb4f07817e029232fc5a90b66197a782c5d50cbd3c0e30982809e030ddc77fc31f0b793bf60ea81fe9df71c943a0c7c30e813be613583089def09a41854ee786c23b9a10ec21d01513bd672b87989de70d7c7594e558e4a39523a1c7ab0e853bc613b82aa9ddf02fc05147058f561c1238bc7170f821c8a776c7c30ef93bae0cc805c9dd3126423f4ee784ee06b2772c0fb08813b8e03d86609dc30c0c0ff4edf80ce283a241c5f70be6120a76ec5f70be611e276dc23f0b7613c2739c5f30c0239ca290c52106513b6603a80a48df3029415f80a88c8f1eac37c463b8c76191c2de4ed78c02104276ac54d1da712043c14ed1841e08340144ecf833227923d0c78f0f421532394c78f0e513b3600b80689d9701041e5833289031e3c3d0447d89020db423e4e6f86de0dd423d46738be60bc4737427f8be619ca114c20b056a08ac114827f007e058c03d80289d9309c40d14ec784120274132822a9d8b082c76246d98db21f04366476b8ed60da2762c2ef04fd3b0e175830a9d83017475fc7b90da13af636d8ebb8f861e6a75cc239046a048a75bc41b023e035275ac24506213ace03b80d49d631b6c3a7c7c30e9d3abe3ac87989d5b0f042294eab862e0dfc027833f00da3aa63ae87b90db93a9e37080708e631ef43984ea5811e0862751c18309e53a86059839907b13a7e167855c9cdb17c47364e9d87c211ea74dc3b10b793a6617483109d2f06040ee4e958b6a196a749c5f104e239b2748c2f50b093a3e12182350345180e2f882710c051cd62f886028d931b2439a4219840a0862746c5f30c1a19ba745c7c90edd0b0610482c104c217841154e718bea39c2744c5dd0cb508be104822e9d0f183432c4e85841209841154e838e5e1eea740c2f7024504a61e080aa824b049412281289cff1f0c3804e7d8bc2196a73dc49d08a539e625584d09cef17c42eb8e71046e180a3d8c5f10bb6099c30146f18f921bc2365c6cb0f62168a377c1e30ddd39d639786f09ce708dc11a86710b6613c2738c4ab09e51cbe3e4872e9cdf186433947378d961cdc1184e2f873238bc7094e6d8baa180a735c60d0b791f4610587d09cd3082c2f986190b79399e1048228845b08241164e0f9afe188c6bd47d18c32383a3bac1d5175d078e3e8877483c3078412181e29ccb0254731c7530dd71eac375466188460382113c209044d197633085a70cb9398610586130509136e105827e89ab17d40c384b109e10c4e26a85a909b50c3e1898235061d29d65248a750d3229e2543ca4b150e19f45444e5f8bc6134272ec6af05d619ca3cbc26f03451b1e1f083468a431d5429086c70f2d396e3ce87518f721d4227ac03d06690d2618d8348834b060c27a41a1834208dc0d24e3786a638da72cc5991ca1395e3e087169cab06640fe4e53862a12ec01883289ca312ec2a54e4f8f561e02726c315098200dc1944e4b805e065c02e471f8d8e1c7a724c7550e271e3c3894e47884a16f2722c52f0ab9390e112865a8e331f0c38c4e4183b201ba71fce1d0e1538f60378e159c2a1c6271dc42906ed38e601b819306a238de024805c9c6b14ac0eb81aa9c6700dc0ca84bf02b938c613583109c5f168c3bb8e2d8f921eca3acc7c10eb138ae38687c30d9d38a62c7854a9c4f14a42a54e258186050a711c04f00dd384617b860d1c2138860378e1f86c206aa70ec7c10db1386e3668e198f821bca70bc6f51c2b1f0c36d470f8f721c3a3c9c7950f25384e1cc83d69c2317cc23986a70ce5383e178828685070bc430c82829c1b3834541851113f1383627c84ff13f5382e27c84fd14d1) (ReplayFast.packedGroup 6 0x4044715815ca16f12d427a50b59c920572823c1b9208d42ce3868e32a1631b5c02e4f8d9c7213047c650af800e0162856c6f50e32424406a50ab884e10948374f898a5206e47c4854a865b00dc260832ca153013c1bf806ca14f1d743b150a58e9e394a851c031064e016c1d28f068f8b1b2c3e24ead883a043475650a1849204aa84fc16b1ccd42761e29056a13711ac1e88346a1333c7c3bd4f15871e3c5284bc1d900e106ae29481b9035542560ea90938a5206aa809c0e520260382848c00d035539061c28e40a11f0e9c7e787811f6d42360ec8e2321171b743ae8f74a113188c2468444a10f076c7115085895e0d2a841c14d002541fe3a987570dd61b5c83f8094a0f300d4024835120f1420622a84530bbe183c2de507f800e016a2c0c41d07c212441a5858108f1186603b903a85e318641788670a0fb0d5483dc047006a41e68068f6d1f9d41de17780e49f9f00d47e747a58f1e18b2361c1db00e518a636186290f4941d602984f1068941ce08e8489205141c6216842b20df130c26485bca0db01240168353201a41ae36690698eb23dd2833cfb720361b8c3c25065822e0e1403890638af641863d686e0a0bf011c80f505d805a011c80686cf0d9a1bd470e901ea0b70dfc82cc1171e05415e1ac8f50a0ab0164108818f02d9414e2608e28a0a312442284e298a4a38a2780c63d20023c02827c5290a9d41367df839ca097106481d84891c323e1a824c3810e71411e2948e58a08b09941155043864621fa7dbc4891f6d4106081903f80f6039281ec37701ca186c14047c58f8a18b281dc1192073106c06a5037893e114210ec0cb043940d629581aa9d1740041bb43d787320f5c1d58e8b0eed40ce1e28f50a063106408b8fa501a940be7898e3aa05b032c064824ea057385403850078636401a814d01b204f050c812c7050dbd408e70e901aa043014c127501b8706406a80fc1171de601b280ec0770129406e08e806ca0330f6c1d150178a5e38ea80ac45701ca404e1778764a023065c71b500f808e016a806c0c300b53886243843c84f707540a68e2084f309e413d8e2c811305340da815b01121b12805c1cd201300ec03450078a5e3daa802c383023e01c2801c0a30bce0292800c5331fff14c42de4ffd814602942f38e669ff717941174ff982da05c4265822a9fef0cfc0e984dd0b093dfe295814d1efd3fd628989409fe712d41944ff18e761e227f7c31906ed3fb61ee83a29fd73e0c7f4c6d900b13f6e1c18fda9fcf01f41d14fe5899a3d1a3dec7bd0d993f8e1bf84e303b63f8619f80ad9d52388a053c0ad002e029a197c4c309920cbc7ac84571fbf154c1bb4fdd885616f27a5c64f0c7a3d647a585bc9fb7047c0364fd98e3e1bb21cec319066a3d441bb84c309920e7421385bc9faf0e9c04a4fd580120cfa7e9c6490ab53f4625f83289f9f0e9c1934fcd8c42156a7e5c043099a0cda7e4c4ab09e13f1e352865a9f8b0e1476d4f7586fa3dd27c1c3851f050da632383689f8706641aa805d1f833db41934fbf8a6614c47dec3b3078616f27ddc41901b13ee627f83289f6f105c21f4fb58eb21d327d9c4bf06aa0ca27d8c5df0cb53e6e3a88f9a9f433e847d44faf801201aa7d6c03901553e6e01a8f9a9f5719b423c4fa980ee03cc06a40b7816e02ec0144fa79c3a01b27d2c6470dbe01b2039c0731c2a06aa7d1c6230a7f166c2a8453d874e00d429f853d08861e043e94fa19e421f4a7cfc14d03553e763a684190e713e6e25d87d29c770e4471d4f998bc6134a7cbc6230b3615327c9c1b91f253e561f083449f2707547c886db00dd3e4638c852903aa1cec00881aa9f1f14a439d4f8d9eda0ca27c5c1d51c7a384a7c4c7390f313e167c281aa9f0f1dec21f4f858e421daa7c1c0471c813e06287851100b93dfe0ed81aa9efb105c3b54f7b8832035a7bcc4c7099e16f23e9c3a7065908c611887d29eef386420c80d9001e1ce27bac4e3067d3dce2bd875f8f5a1d7a7b8c07b01c13dbe02083cb066d3c7e29487389e07011c0364edb808e076c0374ea1808e01ba709c52903aa06b2705c61905e20a023eac1d91c451f2608f8eb70f8f001c03647c38a4a07642be47c1801201ca3dece1d0f73075471147b783aa01ba290c3150a411ed60758f1e8f6717bc75046c7871a1b1a193c315064d0cae18a832a865b0c541964325862a0c92194c31506510f5e2f783d68bf717bc70945e98bd217ea1ecc5ef07b1199e2f5866686830c5c1a0433f862e0cfa3cac4fb1c15085e10282168437081410d433d862e0cf23b2c20b1e051d1e3de876484631ef411847458e8e1d12390c7470e411c563a387148dfb1d1c37e46e38e8e1b8a39dc7c30e75004e3e180128e1b1f0c38647718f2a1dc23d2c7c90f651e3e3e487c68f0f1e3c3ea46c58f721b123aec7b90eb91ce63e087388ed31f043d247678f821e1a2d1c7b70b451d963da85a286d31da41b447638ece0da239dc76506d11ce63b1836884631cec11846c38e7208c2009c6c300251b1636280129d970c541aa84bb00623d92711c37f1c453a8e2fa8ea29cbb17cc72e41a58bea0692729c3551ca50d2e18d834a868b0c6c1a2466f8be619ba143c20b050d0a1610582848ce317cc33843a3863a0e8a041c20f010508ae104822a89e717d427944f78bea13da277c5f509dd)) (q (ReplayFast.packedGroup 6 0x4796133822aa3c7099c2ed8e669fef0dfc7fb51e18596115a0adc14d02b5477e1af806ca3bb3afc02c51db8caa157a761c26d0d5a3b0a8ecc1070249475e33183d108f147560c581e4a117013c84551a18bae180a235d1a108d5474e3718790a337106413b919b0e96441a8e8c2c3061d473e03890d503fd473608891b0a397041c03451c9829a38d28e3c6530b79471620e8389092611fa8e1c02d01863cc28e0c1b300d146de7c181d9236d1ed6078811705fa030c3da515d870645728dfc199040146f608b91b2a37707548dcc7b7236f43540fe51b1807646c28dac5bd1e260c7c87d47b58f6a05048128f02a367011c78751b1839201a28d7c0f91c490aae17f82aaa20f14ac88351ad849206728d5c1d503f946a613282269f2b0e347ca457d8afa01ba8d3c3e11ed53dde0278f74823709dc2958f768097012c08d806c9f4f3e9c02d457d8dc21eb42be401f803e13541a45011805e40427b9c37d1ee646328d2c57b0e421eba8d1c4ab09dd46863c886e300d9467e1c28a0ea33b106408b80d6a0d701241a9906b1c6d0aae31382aa86cb0d8c0078365233609dc37d871f035d466e13b80f501b1466608b81450e021bfc37a8e1d00e201ac1af800701a9465e1318226a32b03ec7885193843e05b239ec4cb098a16f216ec20705ba1cf28c8c11d141d3c26216827d1e1111ee1bf847a9fef013c70e87591fee01ba88fc41901de0352773c0fb0912105c773509b882e1d9c70e848920360474022909a88f71d6470e804f223e01b41e8847aa31f12741cb518d80920cfa8c3c35d072d1b1e8c38cc706f21b1c8c5c49d23130d6c1cb46c78d8e331c8c3c37f180946163aa84810a9146062d483ce8d8f1b1c66a838318091b1e18d837907c20d6c3638345002a014c8c084f1230716e42d484ab066a0f3a8c0c35b06361b1c02883e1092e256c2068273019945fe24d8396a2fb0c6c1ac86c68ea31d441924fb38e9e3eca8bdc31b0d8d45e605985fa875f10d42e583aea2ef095c2f4502180a24082878c10721e145d61379173a2be45c612481a2a2bf09bc0664f6b883a0e3423c495192a22564145894c866f00f419b495b86b6256a515c04906a2016a19ec37d0679256e1f0840a92af0e641d5426b85d209aa485d15f121602340458a2a9217242c473490d86363daa471c0c3042a238a485c90b012224321ebc0b307ad25564aa89570646256a135c26b061944ae1bf912aa2df1ca477e4f099e120392198c359066145b6741821aa2d700dc7d95169807e02a40118172a2cf030c0a0516587a2458e1bf911ea2c307540fc515f91ce252c0478956a2bb047c781515b821e029a2e2c5c50bd1456622485df0cad455e8ab8c21097630a28abc4bf097a314a8aac11100d1450e7bc8043066d279e8a189e70a02278a507c0471f4e0172094c209041e04a2504cad5042a2bb2502ca05141e28241458a0c940b28145058297140d281614882a11409454e23083d69f5b08241078faca2a3193422c514f832a27ca3e4ce191c3a0e0c3e44161832a08540b0514d833200b4729914b9eda38da897c04700d544b6897912ca29306640ca8ba4a28f0dd42ad51458b9a0a9c10c86350d921f3a4c5c5091315450e28d850514c9450628185190a3a27e289fc37506da44f62fa85f30b0544ee0278047175d44e6023805ca26f01441a44fc380623f0a89ac371048201547685133897612f4577513183fe43547114eb7a00a385e70b8eb6a25f44bc898851d0a1e27d2898d12f13f6145c540512f8a32147c28989f2a25b44b48978a5d0a2a29a2897c5110a36297a896c9e513ce14344f0512b86f631aa894c38b072d11ee08a847aa24f1f1c06a51258e9e3f3a891c04f067d3ebe0dc81d503fe1c9439187191c3a3ebc0d5505d81d64172832c1d920c94486332846ca23f013c19e511d86ba446e01e8f509f5310647d451198f02110a88bc6fd0f0944561938781087d444e29481aea0bf012419e4765818603ac03b80950dca387470c905e8cc3005400e8423020e0394330806908aa0bbc15c87649ceb086c73a80c6a2231ec40b6510f8302067a308c42901c506160148ed1030a093a307c60f0c220dda886c4d72217010484e466785c6199a884c015003e05d2883c1d70359441630686a70cad440e15f830ca203172c12d82a11d493b1e1668ec6a1ff14bc2af50fd8c1a09fa87dc41d07220dda86dc49f21b543e629186210abd43de2298459082a188439c87990a9943d61b78e6f9cde11e417b8670a0ef41dc7b850f386ea1572878c42308a543be1ba8452a1db00e40868068a1d700b480650e987620efc80050e78852439607f8f70a1c7108c0724fab87223eaa7d3cfa70d994386727843c9fff158c2ae860f1ffd0f26299853107920edc2de50df822e01b238ac7150f454376336847ca1b7192422850d988321cea86bc1fd00e2435670e8722a1a70e0c08e80709e2b0c6c78a50d1829a00dc25f8e331c920ca27b2c315097616647b250cf885204aa866c1b9008e384c0ea871f0dc201aa865c3830836406c371876a9d6300c41bf83511e063ac4194509f8bca427a864c14d02b942e60cb90b8a18f0ca43aa87570e261b5c0ae90c580120172861c52921793e361a880311f19430608c8916a17f0a0430d8376a17b166476550bb8d9a38e285cc02f097a) (ReplayFast.packedGroup 6 0x4a260a784b28b030c6c2c04f0d8a523c32943c0ff00f63c1a942c4dd06914a0e0eb9242929f09dc076894e8d3f0c0c332869ea50300d47b2454d8a4a153293fc2fd24fb075c0db81fe8b03160487d503f81fe40fa93dc3991c5949ce292858f24e5496e92d87549deb166477a527988363e2293bc2c902e5496625d803524b20ca2868c1b521a149d672b81aaa4e700dc26081c31ec549c6104820d02e53c867908618a4df12ec2a846bf8cda1afa7e8c0371fa149b6104820d0b5a16ec2688172a4d7138c91d526982020392933c0b5049d39560e28e54a4bf046492f52658a5206f47cf4ef5897614a40dc8ef5000a3d8a931c7ad24753bd68238ef50355490e0db9242a47714ac91d5261804605b292fc0ed1e21496e0e184810a52496c7134fd781de00c406180771fad49760e28f3e9c4f06e47134eb381d63aca92dc71f0e2643240f68f9ea4b31d542409046a3c305243be8444a0671e0c2408fa28e8b1d143d146fb8186186437d86f70e263afc81950159e5203fc21190ed23c2405292bd2470aa149561e091cd2029494e1e09014a497070c294924aa4a30c0c24581449f0f105c24480f9074e3e1a927c491083a0444229508d83924232925d24b247949362118456a4973bd47cf4f338186186407580771e6549260db80ed04ee441c3a5922686d3106c1b48618a48f49141014ed59dce18ac76a52459d761c92921c2fd01da09dc0ff80d90e4548fe07c923ea48301ec07f80a4a47f0e9c7db523d8982070c2a5523b83ae15ea72cc2e9061138ce0de814d0a52396438a8e32a47303fc8ff523788aa11641df8f58a083108c8205235891a48ce1808144a46308241068174a45f106420b8b90a45b3f3c7908fa8a45712fc0a690b4a06b053481a52298ab60dd42285049882e14ac82452278836046406b42d58412082c16a5225841e082c07252238b0e198c23652218caa0424211849d08a93f762168fdca43f0dd42b0521d8036009c0b64e678bca399a90dc5a70b66135a90cc64b21f93d9e1c08f66a3f3177426b50b5806e42d208dc0f50235058601981609ceb095473a501f81d6407a818c0ef20613e8601a8fa09f1706e47c54f9183723e4213dc1b504f547de2e991f8a057076c815519b836e466a8c8c3832321412e077904a8b030e342c0453d86ce14f23e1c58f0f8546762e491f6a28303bc8ce436580220d924adc49712b5430e0dc90c28ecb00b43b249e7a282279a89ac23f2269440e1309102a21f09c48874e138372384a3e9c0350fa547c612b91f0a2470dfc891517f871245fa80cc42520313d8e7b183289d8f1784763521786de157a90ac52b035d484e1a78f74a41702d4095446f8cca11ba8d5c2e703c9464e2439120a13b17942684e919d22160a847c74d0651423601f9192a0a70e9c1965051807a01a2826c0c301253b8e0818ee2a01b070c8294fb3883a414277fc0f9211d3bce027908c9dd70e248c74bc781d63bca035c06b178d370e1c683768e371c3c38d4dbd813600a26d6c0472035340e20b844099670c7477f433186aa36f2035cd0319660cc43668e1d00d535de2978c4b839a1572198cc4b066236b40188d771a870d54775406b9896011c80d8dc3201a350c0354dbd833242c47294d03866236b41aa904d066236b47d98c4b00ce417483d8d031b7a108c73d504da09a0e941988dad00620c9c198920aa09b1d5c36b83311b5a312c023835521d54056086807b08464054872461981d6186280ec1cd0ac1372606180eb2039371e02490ea86630cc46bb4db586ba13d2198cc4b008e066419887230e4e387475f8dc70f7236d26e3c03d1b9201640168dc69b9300f40618dc7a13a32ca198c1991b920cc48268dc6a30f3fdc366504d837246aa819c0591fdf00240ae4dc9866216646e34d4383aa35da594c3e506890ede1ae8f5086630cc46da80491aee312c1bf83b70d9a38743db43b7876e0cc46da804921d62ca2595c3890926461a594ccb30aab01041ae9032876f0cc41a98db4873b41347a84331876e0d5c7f28d43073a1554198814d005e158c87f84b51b92065c864870b1cae38d46bb4331870e0c64307865b1f6217741984555836a35da1cec3571fca350c1db83871aee064c0d9802f1b7a2cac594803d09ea12d42aa8c4b21920e743858dc3077b0e0c84d43b7877a0cc41db8b2b1652132426190011eb20e1c7f743b7876e107c82b80171fd9403608a811721ce340a7d9cc4b008e00c47d987570dae0d548064fb39aee011c06180311f66350c01d80691e6203a402386cf0d9a1bd470e901f1a06041c1aa8fcf1b793ece0238031032601647d986cea16b42d41945211832606d4023802f04f60172907c03d077a3d42235c11d0706122420b846aa41b0d743d5520b86aa36b2904c38300d9481e01c806884f71b3470e86cf0e3209ea70fc1d51c3e1eda858d0b10ead481620b9048a4070d4c7ba52018a4a162c2a55029823a40a28ffc07b01bd47f6304862ea3f7174410c517988c245e28fcc091086e255a050c5e7014241128fbc2a502b2085a8fac401014547ce2e68218a3e3171c10b51ef8bc2399a8f6c0b5024545de2e39176a3d70bb42c341ad81de466206cce571c3206b40d48367001a03622f4c5e90c5e47a63c787baa0570e148158f7e8afb0e142be51e78c9a11528efd1df01a9))) (q (q (ReplayFast.packedGroup 6 0x3dde7bb8de50b3a35fa7bbc5990b2e360a3afcf770ebe2a2e2c584e30a4a0df42bd4a87a4ee05c2528ca51150e2a2c9ae4a518cfe1a1c33c8a5095171a643418a8aa6bb19fc33b8a4c95171a3c545535b8cee1a04523529f84d24a7a86ac1d521aa1eda9acc0f920e54d5e1ae92a0895f0c6c0838423093a02041bb8661210212bc1a4535580a641a280ac3c120294d4e211810308a53c5e3248f16a6a312d419b534f866e41442ac8456a69b07640ff4dc388520c6c6e141b19c2a06c28aac1cf22a94d2e00a80531f920cd2949c5250b1e497231cc58f239d12562c78e5487b7125420e8fab0cda0f6c31c9292a693073c32590fea68f126c8945345837207547cb92451dc14d0e1ae918ea68304148d844b1830e12c4279533f822e42a210dc255011e086a529d33f14a629143438a7894a71a1434e8a52a67f1a6434b867f14914cf67b68fd0a5830d3c77952098c9243fa774c3911dd10e8624692c081730e8405c8082a3cf127c8f34f2b808e4822390c6fd0e423caa99dc6f501a94cd60c99334a66708fc11981a326654ce61e080a6a66f1d648915335808e09ec89c5329832e4ca2999c20d041200ec0e6816ca66314bc87d532f832a2a42994c195152938d611f8233041a4ca238bce3503ae1c5c0fe50d5a1aa07e2925c1d524954cb62ac84d8a65703ac57453298412068c0b6532780ce245a932c105219d243e70a926491cf239c09a812d12b1239e487813111cd4c9686a8e54a63f00f40e6931ea6470f2c7d6532186ce110a1e2c3c522354ae6105820f2571433e11e82410416083c06f90cf24494c7e1068209099a05d298ec6d722714ba608392e89f5b04347d6410982124ba298dc5cd23f94c660e78068a62701dc81853058852041491252e98846489216ac1110caa073c16a435f814a0994055411b9c3206fc1af811a888b03ec2225069895e13c2040c3dd01013d8e7b18e51000241a43cc41a5834a468c26a81709e0310741e087791f66193c78052a1874a446a040c081260949a613292a09cdf0dbc24883db1cdd40660409018a453127c324922921d2156a901c0492405485608c861908364c4a3a2c0f7042a071c3128744a12706ec84951a580f649a2849c27724293f5620c80ef1e753ed6017819720d53abe02492131f6a394a2c6c6230b191d1697487450aa11ea60de80490a4a0d4c25e858b1eea3abc2a544458c5611123d3c5e1045d0bee292837d0af61e9c3d487190eba3f54849423185f608c229cc4ad0a72169c26947918dfa1e4281ac52b234a40d298bc82f02ae20da049c03301ee08540495215829a4852889c1bd2191423e25d908e8e9706fc88940d38e96034a98ac74d1fa147e618f83730abe47e42ae53138dea1e24236531186ce11b2987c55f0ac614c426b4ffd816a3ff274ac5ab1d294b2632a92c8a38f193496446418c82471a4c0c959130219f44c14a698b5214e24f2c9e714d2298c28489e4a61b034c06b800d06ce06ba985c04721d54c2686780e4a60f0b24054530587620e8a88fc41d1d391f1e08b87c7223d4c0e1ad917aa2a30f048a84e7b878239ea980c7691ecd4bfe0c28189049d0f7e1ef83a2a3130e1c8c4435f84ee0d7a968c11725a14b661c4849325b10d7e1af83611e554bf61ba8456a5f7125c74e52f987063e9a97bc117223d4bd6098813b1f4d44861c2841b023e4482979c11d21514bc61758586a577083c95d4f7182023dc2977c11521514bb61d28fb2a3170e1c8c552eb822e444a95ac2092569126624c8faaa22709dc889800d01a53fce3a78ff2a5d3189418082aca5cf02d406652e586aa0d3c5ee4f638a4a12ec2c58f62a5c70d6c1a452e183b63d9a96fc3830e714b5e31192d6a5bb1ec40b94f9d9f3a3f3a2c6c5250b1a152296dc5250b1615227d3c0471f4d008e011801901554b6620e847aa5af16342a652d5a04245ea969c5250b163b2a968c2771ef54b3e294929aa59b114474dc3bf1d354b2e25091289e77188c79d52c98846042422a524d82064932681c4891a05036613b80d8a58f060476452c5821e11628a8c10f22a13946292858b1ca138b616c8e2c843b012402d403f807e0872961c19920d54b061818148a57f0c7c0a78028a57b122c1818146a57708240544ee18b363b8286ec49921b94ae621180e6a56f177426c52b584c2093a959c4bf21693e8620c8fa0a56311641d2832ca55f1884786510784ee441a955c00d1f09452e0188e530332452a88bd2ab222e3ea2956ced30aa14aae20c83a701e610fa954cd8509c6364a7b2c52903723d92953c5f70be611f2952c1c50c561542951c73b0f4d4a86050822b0bc2116294fc2e7061510462f88410a53b065c8644f0b81da030c10a8f0aa5370ca494cce5b0a9d48162929204828304640a050c581da4312946c4891dce03ec73f527da14a1b3a8dace350e2e49f2862d25f0e021bd49464f1d82323c7430c507f81ee02520a0c0ed02811d063a086ce9c9b00c472684c10386064c3ab90b50dae43127ebc03101863f3c1d380f920fd398e7e78e631fad45a602d805d017e063c8b44779876a1de229fc6250a7d1a8e2cd848d0d4518e631c864523694a5e30d8284a52b046420d846ca52711441f486b8a52333d4947c0ed251b09dc913477980fa4062351c3030c461a8a16ec2dd0ef14a2e367874f22d5) (ReplayFast.packedGroup 6 0x33e408b80ef178202fc06080c5014a400c1d285bd064e12943a687530eae387470c8e4f0dae477c8979141088644e403c817b0c120b6c3144bc180622f023a3d253194e00e461e8bb9008e1d240188d9f0e8e029405f8bc1a4fa403a3a4c52d1b2a494c65381431b36007403a807b19f240c41bf93031b191d1e0a18d9b177230f424b803107120e94193874d08f646246c6457384ee24ba2b0d253194e042c01c81431b362c5c58d8067239234e45e0818f0ae60dd4213873d0ac2390c0b745738636401c1bb84d5200208940b6452d8286366c9298ead194d0b7e2c38583031613ca0a1cc3d17720e0c16f8d95082e2c6458a80470912047478186db0dbe3bb437a87050f1614b467c80ef2062340c7db800f00f2172c0a1873a8a5b494c65390a7065d0cfe020906f06690cbe2aa8d8285bf3ecc9298ca7062e0b7c6d0833f1b2a43b408681b3187a013c08e923b1b3e1494865832e867f494c65382df1b420dec18b8417091230f45dc804f023a36b436d86dd0dbe155439d875d0f16360c23683510ae60cfa197d01519f10c161b6832e85bf0b7c36d92f318790b7e18282df0e9e0d346c18bb900620ca425a8e5322d6367c6bb8d38860b494c2aa8ca685bf494c65382df078a360a16fc74f21022ee20a1c6070232489c2368143028a0b7c148825b060a1d242968746a51710a474e508ba1164cfa929d2531b060d749458bb90186365461e804726b22c846cd4f7f837a3dfa945d2531f82360a929cbb906aa2ee461e925320ba33e2929d0a7177148ee805902b1a71481e1aa8fd69f67462c6c643bf877e3eca8fcc355177142de0e79206a10330f41aa80311ca6367c85391c919f234e482e8bc120160734653818f021a042c6ca806b06520c9c25a84ff074a05bc13b87b122821bdc323875d0dbe448c6d68d8d12b6366a5e0d0a719f200c41aa90b7039a420461e8da1227214bc5e051c9832e00c41aa8c3d233f4a2c89c50a7a33e34e40cb90a6a33f00c41aa919f2016367c72984bb0eaa1d5c24086d7187a011c02d900b1b3e00ec0618ca7268201a4929806b03663654315904ea33f03fc0838ca71fae3652853c03106aa42dc8538fd1064e34e480580ff020e329c1d38d94a16f00c41aa8d9f1ca6429e61e931d0ead420661e8117233d41fe13191ee8c6318c42cf8634a0ef0824131824e944b0ba409542a5854a0a64512502f818641fa7f9c36d06de187a7c0c6830d0e27ea513c28d05460a745134f638186403a7a4c199032a2e6a528c66314a13cce341935a9c7f0a5c98d4dc5869e3d8a6dcc31923f136c60168f328f870e143e14da9836a47226b9c07b20ed086e2e9821a810310ac0404279840e09e2197c319065d33fe1ba9080995f14ac8539202988f3e041944bc38c2a0dda199c35d0665247e623891f069a0d741ad8da9178636c4018837f1ae6066477991911c6e283c6e283610d9a045c1c584971fe53116251912896430e247a4491f988e247c6d88bc316420d846228da900620d448c881991ae5311659083610aaa32bc7e08db9009e030c9ac4b238f7238fc6224b2196462c846b98bc3216e36a418c855509ea446c65785e3074a0ecc016876519fe40bc9618dc4a16f2f0c6b9849707120dfc0188351033238dc50786cd022e3fce23d842919fd247e48f83611fc3125c8c4491f9786311c6b98fe11b52011c7f9901b0dba3afc85b891f1b7211ac1e8840d017e3d3a48fcc471786011c1c38ff320361b7475f86db0dea047422d8fe11b5200c45918b21095e33fc0928619195e04341aa805b123e04ec4da50b79ae62f0c7f08da9074a426e0238fc29fe70e0c5e18d73008e0e1c242849d094636e4035865d061e105c235811d2136406c1e886ff0dbe0d1c8d792bd24a21e2c00e8015195e02fc074846d014a198c1fc8a509fc32c8c59084f522363f841b08ff31b8a42dc26e8d7307062f0c7c186e10f5a164c91d4ff396422c8c27a911b1fc20d841d983c31e2a35cc85b84ab1fe542de5908b2309ea446c7f083611f8236e45e18047070e0d141e8846a9fe715546578fc11b722c8c5908fbd085a33fc03b80f303aa3ada7f0c3b3078645f47ca805309563f247de84271e29387e33485829b83013c33683911b7f161c2c181d309ba3f826dbc3831c3a1ce4005901a9b4f00040028e1e9ae3045c4914d3f805e064c02e4cad86521e042204c45a66a064c0da834d216e43225e0c6cf1fe615721b0cd71188a2f040cc83611b4e00c41aa91390d9e1b343a78e1d1ca645ac1948f831b7e34fc25a8d771b810d861b0855519590d866228d7103aa0d7488d83a51782011c0cc83611b6e00b406180f900b21b3c13d80610e3234fc04a8fe5001a06ac6df415d8386057238bc5930e2d3dce27181d71ee54d8e74881dca6c3160c7488f40a6bf0d448c3535d860601aa906c4a3072d42f625191889b5f0d447fb44c7898e3ef267ec50522450d869ae810d21da06cc5e08d71188a36bc67e8117241a369c01883550332283c89c83610d9e42f43a78dbf1fa2402c69f520da41a4d7284bc385212d4d766228cad1f82369c6d78cfd178249de1aa905c9e6b3cd436f4fc186ba483a7a7c3551e9d36be8c58daf1f82369c1ae8333178234fc9a1838b1f6a37027e0c49d21e20e941e08cad188a00d48c58daf17820d440618fc1201d)) (q (ReplayFast.packedGroup 6 0x27d44b14163886a037e4bf897b0a2a24e200ec9fb12e6297c17480e306da037c00e826523fe08ac2f285db0b520b0453f8587061e1ae420283ef02c9006652f82e913f629fc4b9826501d2058c18786b7003247fc06f80e304560fbc00e836d06ea16a42f284050b0e05961a384f70f2a296a00cc0e903a20dcc0b28069002a00644f8416582c6099452f909f02ca0c3c35b84050e9244b20e8c26502c60c3c35a81d11932427c2ad849f14f907460e88c9981d240248d4809f00d107460e8816584ca427c0b1830f0d6e0594202912c83a314ec0e84b17a13e157a53eca7d01f6247a53ec91f01da34724f3c337213e41421a1c34301f603b468343439b4a03bc67d416381d20d0c58b809f061e29fc034918900aa1ae48f1840902c60e5c1b58c2e868703a458b80a104ca47bc1a190ed13ce058c617918b00a90d0e074826523de2c5c04f834302ca01a21a1cb1701d209948f7900b0cbe027c034830f0d6609948f78b1704ca427c8968163013e27cc279834314f92c5e1878a7f0582099411585db0d712a0e0ea9242950303dc6654a5f84ca0c224fdc26505ce0c224f8c265185e033204dc265013627c24fbc26514bd279e1b8845293cb03bc606498d8d6e11624b4c5f10be61ae24b0c9611e8a247a4b0c6270c4a375a4afc95f12d210d44b0498b863213424b2c9fb13ca279c283851f13ed24f64b2898b127a140449f498b8a36262a4b2c941131e14144c649339266141c28f893c926724cc284896494ff17cc17592b494fb026c95f8c2f14cb0c6c27949fb93ca279c541850b13f5298e675812292cf259c4a0850b1319297e04e80cc94bb0e3c2c383751fda3c4a3cac7951a5629942868a6293f312d464c8b1693eb24cc28a896693e308ac2d580828a2727c427e85170a2627e24f8c9f10a0e142c4fa49f193e2147c53f4a5b94b6297453e851914fd297628385031501296e52f8a5b0a022972695c50f0a262a0a675d30901bd326628a850d10492c5e41388d50a22231a4f9c9f31c1a2a0458b8a7e92f310ec21c889c92e7099417283089257157c2684921924224ac4b98469130524ae231846112f12486491892108be24aa617c09f1b7909be13791ad22bd2eae1a692a0921b11ec36643c5869e3bfa06bc429069e11ea060c0f920cd01e65d583c51ad630bc01880d71ade0d547eb8c99018200e46b6807906fe0d841c484971b7e1d6c3b086f50e9e1b5c37187c7064e403c67583a5250d0f161e28d2a896f0d141a384ab031a16f47e4842d0a6e24321e2cbab06a62eac6178047096e446c1d280d71ade0f1464c90eb01f21d9406186cd20e633ac1b08429071235d624b847a896f12dc5d54afd897e065c85a44b7869a12dc57e836081af2eac7e080d69a5703046b64afb86a24b62060c35b070e0e5c5d5849706c212746b78485185e36b408e86df0e0a46bc64c910b1ad60d54060446b808e11aa25bc4b706ba35aa25bc34d00f111963718dac84f3065c1aa922a8337047497c4191809e0d3c7f140d79b3e0d848c584651ad903061b0807980622bec6178dad0706464408e86db033606440cb8fa70dea1d3c69580bf0182030c19383291ca600ec64c83a50b9e12dc48f9241201633ac074841b01aa035c03c827895fb0d746b58bab00620d6c6b68389092e2bf41d283270e9a1d646e34afd97560d746b5835b1ada35d46b78fd719321de4024803115fa2be4714875b0ec21d3c36b83291ca645ac25a891f1a5645a40e682251ffd38a65d5835d1ad60d6c6b684970712371e6178dbfa24636fc70e847b267e10a46754dbf80621b343a68fb91c6d36861bf91631b820f441ba8faa9b3f35ac6ba8d6d07122bf457c835b095e33e26bac3511aea3ab464c4d75809243ac36692d9185d11965d58d7508ca247a6bacd75039a34ac6cf81b3163212fc7e08d6a9b3f1c4c36a90109aeb0d4c6d092031b3e14bc6ba4da1a1da32643b086d706a6371a6cfc37b08b6480c8c68d7509ba0e2c90490ff0b063a4487e446597560d4c1bd83170a52367c6b58e530e9a38743ac873920be11948548c2e9b3f14a41a9837b00920c5c7e08d6f082e1ce4366855521d632626cdc04f06fe36fa6cac11d212d36360b2907e9b0718543374d77862a412269cc64908b133e6248841d07c245ec74e8f6b194f014474047a58f4a1eea61ec02f00b12f065dc8d3103322e825dcc195032e2ec2361c52b0d851d7e0ed875e964734ec13b8ce0963716e42d9842e963300bc94e412788e6049a58bc50513e92c5618d8b1493e72c5c58c89f309f627da58cc5150a1229f258bc51b0a0214344f84b15870e0dda51dc33b17b51e7608590b68e93090c11a819c8e8f105c1c180471f2518a6023833180620cc2296c52b0a5915860178b228a5b164c7b944a5a2261c54713432f863242ac74542db8f3a38a2062d253194e0cbc8fc9253194e031419741438852439481f8121268242fa062c52d24a6329c0a18d9b071203145dc8779214e33e461e91c9210234e43a68e1d267e36341ad8f950ac2402a062cbb9187a14b49298ca7018a03fc67c80e91b3e042c035830f0cba2f0472981170a5a3654315874d0ea6387472790a920b23d7c6c6813f06b628ea062cd9f0a5a36549298ca70072050c6cd8b19162a2c5c58d8bb9187a00c402387790e921d1c20a8429084e) (ReplayFast.packedGroup 6 0x11c44bf417f8bda05fc170418b8bea062c1274e599d723962733c5830316161a730c4b109e60c7c01443cda3a611b21dcc3b9079a3cda721cf8303b20e148314e2985fe06dc8da43b1899640041d890da9c4300dc86444118bee10424bbc18112ed3836210860f08ad371e70e85250e72002c7204dbf8bee17d41a24a7b9eda3d3a53cca7914f61a3c5244dbd847208d40954d9f81220862132c65504c935c698380a49adf042c8d84d6d86e6073c695cb110abd33ae29481bd0a9532be8098e60995b0d3c7b24c998c6e190c6594bab880621da588c63f0ca232ca587c7531c9e1d5424080fd0c56110c583c3670a912be620b86231c411ad635a81fc95db00c48634aeb8e923d52572c5e10455265e0da899695ab064c01786d89573157c2ae8621096a32b2303c48b2241168e25f90c88953172430384a90b452a56776873b21f21102542c41725bd29fe0a690b894bf11b40e986630b0d29760e18078931f070c0c9898e94b70e241bb4a5185860c3250ece1722b928268ae811f083601dc4fdd33b0db527d61c4842506ed27c63e4877a93cf0d747f249e386ba131e27a84c7223527662c98199236d15fe1c181d90cca15fa4eac1d51de927461bf91ba932f075c81a42fb89c6075c17d4993a6be44e236cc04722721b647204991882e3e8c311848721c21e7a4c7c58f236d263629481bf1e7d262615380910c5d17a635290fc84bf097c2e085e8930f09b439a497f85d63d024bbc2f324cd25d62e682a1042d25ce1cc808f0759168621384788b3f167c2d083aa92e30b3473e496f8bb6479206ec0dd1d8908b62ed8267045925b604e82bf0bb64112063c0b1018d1bbe0588399011e0f6437780c68c5f172c10c87330d921dc43e783ab0b4218ba4b3cd831d1a157a1e4d00b099a3f2c1e4844f2039258e1d2935092bf159433a85910cca3a345358a850a0e142c544860313f9250e1a8918c9283065c8c8493f9c3a36b23b5c525070a1daa49ec93d023a046456192b9156d24f65638b45022e4ae457549359c3a457247fc66d1e09134e1fe83f70d810a563329214833b41745d5876480870674576804326662c3a021c53b00860674576803b041b08fc11981a324d9077e1f2839680870674576931f046608fc0d18043047a09041058ab90392019c57c90cf15ca048c08b80ed1e3106760a881df0b7616b4994820d09a6135c2ac835d047e08cc0ce8a95052a0e1c1cb89350b5a16ec11f8233033a2a542db823d04824434251849715aa031413f8311019a030c52888fe926b16b4119920d0e690a562dd85ad047e08cc2798b0712ca0d4c39a89e3188a24d2106c23f02a208cc0ce8a950b5a083425f8b0106ba44b439a84a3188a46245888fb5160d08361068b0f265208fc0a88233033a08244ea820b13b2077c0a881cf15f209dc504829515ca03fc49d420da6522a5401791130e261d547298db51601077e0a885bb0b5a08fc119819f03be2c3c26984bd265206f44e541df8466054411f819f2652077c572823f047a09041058ab903ba048c08b89951326069c4cb41df952a4ca41198151047e067c12081df1602414408280ff019a2be456a80c3037623c20efc14d0466054411f819f0b7616b411e820b064212fc1aa84d713b242d42ae81a70a5e077c4e840438b7616b4106820902da05bc02184d092730c5c1be8cae926f199424589c0926b2c442718b06926707641c291b8925319dc33d8a1c924b1e6472b8da89243389c75e87b68f7f0d5c27a47958902389a3c9c1d51c4e49140fe46b58e4a1c647cf45e583324cba2e2c1d5121e1ee2170c2e1015e1cda197c4c9065d170e2c286708a1f0c7418c8455079d123e7f98478880b187c65943ef885246921ebd30f06250b0618c855f09b1099697e91da84bb0b9c188422585d609fa0e8c2eb0d5a0c420b2c04f2425058e70e86e481c703bc6b840a18a524d1204fc0ef01f231ea00cc01903a2027c05040dfa3d247f2050c2bd057e01a204dc3710051020e211841f01050066132801904860c2200ec29b23f900664fb801d01420c3c00c86b31319006600e8019061e0744876809b0142127c22c8d8d01bd026e00e84310032297c1748a7f01420994242926908b2114c876841f213e363418786750d66026c071893b1282143449f40e381c6058c0b2898f0a22261a0b2c25d0b89058e3df8793091d038e4b8851b12dd037e4bf897d0a3624e200ec0df0bc23b1c13291ef20161974359865f01c6007204dc45b124246241f1401d803a026c00c8a5f048e27ec53f80a1041224f42798a5d09e1038e13281a281bf074404f82650142007452f80e313ce00641748a7f0f2e037c8f18409080e0fd423e892102c6179449d89630a3a26120b1d00b02c6257c2878517127d058e5ef8d8f1baa430c6fc40df810a02840b184b50582059420283f301be24841128971125226444bb85cf07ad08962e18515126a24544a183d7126d058e04f808504ca02844f38163044a402c1f786b51cf20b040b246b59266259a1f7c265014210141f9892107de179684f806887df261c492896d1312037c4ba85c107af10d41eb41638142099473382c112da262449d8165178210140b142c18582145c7fa42c1930e147c49d41d184ca0332071c09d0225007652f82e912e600741ba89f701c500764fb801c82cb)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c43480c50aba220c6dc862f03e605a440c42bb82d6073406281a10ea22062153c20b02d60dcc18e88330abe184c062855d110636e439e81f30476092c0d18818853705ac1b9801b039e4c6414d82bb0abd0a6e0b580c5039e20cc43481b5034e21140f085fb1ada4ccc57b416b8eee1d8c06284a90f661f2c25487b3018a1d8c3bb8371004a01ac0e2883300ce0a6c0729013054e221c42b816b05db21fc2a08882853712a43d987770ec6031403581c51066019c3fa83710536197407680f71cf6321a14dc4a90f661ddc3b180c500d6071441980670c6a206414d84db05da21140f688828c6b12a43d980c50ec61ddc2e687cd00d6071441981670c690a9e1b880250fea0a9c65788868f9b12a43d980c50ec61ddc3e5c1c9037220ca3d9c30f2362072415f921d04d23a3c188476397de0c6c2e68763018a31cc0cc8031063637d41b9836b13261b6470447778b9a0c6c25480c50f660bf40358d6f239a1dda3d9c4a9018a173418d87b300d64d046b791cd0f962f745cb8be516da2e0c03b837f009e40c23e5c31b229633246308def1a320e9c3b247b385fa03123bbcbef0ec63804639907b19b51d8e6fa835117dd12a62e68319062603140d08751095220823a8c1990e6306545d444a9897612a2378d04310f118d625d887e8c672314410851b118d173618c8c5706360c646e98bd306a60c645e9831b1ba601243198cbf018a18d4687933f0dba3afc69f8d4f1ade01ac18782fd01da173231ac319018a0c6c6e9837f00920dc400d80ff21ca40fc034811504ea3c0c36e8ebf1a7e353c0e68f8b1bc918ce18c8bd30636374c1bf837106d600b47b180c30d9a3e9c08e8d751bc118be31788330526215a317c28d051620ba2fdc37306d644f22e9c7d9027e207a2e6c7f500ce06dc419459f83e620ca221c37306d6110a254c4bf1acd110e89e8b548873066436c43d99d7e3cba1d7c5dd09a10a6e3fa88690536221a1d6c19706aa467a1d5c2391d690c36297838b0b0d0bbe1bd804f023a01b4170d0251e210b763138a39148d0a868d09110852f0e9c84d42739cce39c42c1426b8ad21cea10cd1190fa5085e213873c842736040ea8c5483c706648c8418b848613cc748417f815235c48f1417b8706105c7c94179a23613d41d284b5255a110a06ec02d074e0d5488a40c78c1a175435286588167175c26840af8ea21d8a00ec399018e1bc41d640198166261c35b8a590032244409d896b015e0afc5188255003902be35b8a590032244409a89b905d209b41844019880e29640578a3112da00644b580b5026226e2057c40714b2062c0bc89e904a602bc359801d14da173433a825307ea100452b8a55073210d41d5862f13121db414b896b03c628dc8bc80dc815f02bc0bc89e904a6062c2038a5904da100418683f514aa0a2452b85d304321ccc3b891f712ae25ac21a82c714d902be0bc89e904a6101c52c82e705d20b9450c89b9146e05ec20083f5015e295452b91790bde0b720bcc1790166261a0bcc18b04da05e4747830882f31acc536817f0b9a19d4535840714b20fd42008a5714aa0e6421a83ab0ee21f3431a8e3f0a8a05e451b418b880202cc0c582058d66261a0c5c08504da29b40c5825322e627a20c5ca55012225ac042818b042a054413789e9040a054c1618a10840b10e403c418b94d6101c52c869114aa10d42e9817f042e1b243e78e3f146e0b941598ef882ff0a2414b8a3705ca3be20bcc2b1142102ce2ed8a310bb229542ea8a6d0bfa17fc0bf8179147a02cc1448297146e0b9418641798bb628c40bf891104aa176452a808f040a175c53085d514da04cc15091010e5a1ccc36481e30ee205e41f68a59086a1a54317417f880e29640c589b902fe04dc51e417f8bb229542ed8a31031626e42ea8a6d0bfa101c52c843507ea295c2df80af22a602444b591790eee1cbc230847d0bae29843988a1902fe46748e88a1082ff084c1b091d102fd062e2fe85ff03163a6451e418b8bb229540c580b50baa29b42ed8a310bae298412882a112ea47ec0ab808522be27a20c5c0b507ea295c1cc85d514da101c52c84350bfe175c53085db146216fc2d685f10e661b243b887cf23ee0ea44b5827304d628640c5897714ce13fc4f4426b84d609ce2fe85db1462175453682e905de28f451b82731c7d09ae2ff85fd0bae29842ed8a310baa29b41358a3d054209cc25d863084d709ac528817f85663a0450840b38e6228642ed8a31040a175c5308a6d0b962444047825504321cb439986c903c61dc43e780b302f20fb452c8435075e167c25d863282f324442e583a5112e295c20685ef073202c42fd83d912ae1214254837b082e3fc423640b383c6176c5188255040a16a40bf813514ce29641f68a570bde1ecc170833902f213ca057c0af016624441fa8a568e630b9c136831084e709cc2038e6d14b21a5453646b58a521ad206ec0dd137118b61658d8c887309b41848a6b05ce07b450c401d8cea0a2435b86b314b229ac53685cd003a28442a28e8b1cfa28644b582b3146e182431687cb0e62085c0a88153221e27a200ec5cd05120b0c158896b146e10e400e87cb0e6247cc6cf808b1cf13a2e2a28e7d12d60acc740c1a7146d39f621c91450116024473cc911080229524bfc41d08a90d2e810834a811b024404687da88e3) (ReplayFast.packedGroup 6 0x5aa0bfc8c909f620ca0acc2d10882056410d817f0592478a0bfc21b10ca1a34301819f0542232418c801b004a176445387630fd613640bf808f097a32ea3b1c31f06361024751889509fb13f4468468d90ca067c15088c90ba20c6441481571a8e1a340b58407091a22fa346c319063a1fac26c83e90bb20f3c459808501620ff43b18e7489b31fac18c801b004a229c0bf89b885430c7c18c84d88437067c18f83190166054446487b110ca174415088bf07f2229c20387eb04361ccc3b883ed12e622ca150c16b0d3a235a0acc0270036056415087b102e90566168819f063e0c64346815909b3175c26c468da3c6042c11641598882232441f819f063221940ac87f91a951106168819f02d619742ea87a108821a1c4628687059a218434382cd059e009c00d85d50f4205d4346883b0ff30c640ac87f5837234b2346c3191a96056441d444185a2067c32e82cd059e009c00d85d50f4205d432b860d0632210443384411196150c34647a1863e262a220c5d5033e195c30688d885a309740cf816b0fea25ac4fc87fd05a21a5434487ff10021754306865685a327e43fe82d10f621fc2168c7f913f21ff44b5825d0fea067c0b583730632006c18e836b004a084450887d701461fec3ff865d0baa0f3c32b91050fee3c243098801011e0b443438cbb196e31ec0d9841908821e0c29487a08ff709743fa816b0d261fea508c9f9080e1ff24fcc25d0fea05ac34c87fa92d709743fa816b093a1fe434e87fa8cef235446c867711ad255e34088d492232b6c32042e785ce4bc2346c1591a9519ce2a0883688e711cc33943fb8036009405183fb01550976187819f06321a3416182c7057e3ddc488826904b924460cf83191eee05ac110921d1222255a28bc829112a145c4644957863235fc6a58195104924462cb883b0a8f23142a388d68d1b006c34680688c6727e43194221863e0c64013801b06261344110816c84bb0c4412e818b0426213a44bc31f063608dc13484f312d51a360cf83191eee1fec0cf83191eee009416282bd00361a3446b8861112e028c3f3808b2362322c65d8313097a231244bc16b080e38c446a82eb0cee2362346c02506e20ac407282c5057a067c0b5801b08aa217405180ab080238c4175868c90bb0c6418d809f2362351c6bd8c4f1b9617146eb468d90ba1a344608677117d1a36340868d11bd217646d88dd0cf622f20aac0d119f5054e98b815302aa2172445c88702d60c6c3a888831cee1a44440887d06760fb443d47638ec622522e1c5c311b61a6c45f484586e60c7c18c855f0ab6072c4b6474991ba19f446d42138426076c0eb8c308bff35ec0ea8c4e8bf70c041818d6a8bf31a3443e45c38d1e1a5445e41f3863e0c6c0f9888086170c4444242a7863e0c6c4618ea31041067e0cf816b06e60c7c18c836b06362114185859d0b222c046c082a7112e08dc13685ff09e632cc2c188810c1a1a4c46842a7863205ac185859d160221140cf831f06360a9c3a887771622222c2868ea313f217e443f450d919e143446142a7863205ac185859d0b2236040c5819f063e0c6c188823704d213cc15388ce83170dcc18f836b0636062a185c19f063e0c6c4668ea309e608dc121889713f217e41888882833f2444508874902d621144888a11088613741b9831906d6170c2ce8501160225dc44288c71d221614134830b030217ec0b3819e8b8705ac42289111422110c26e88c511aa220c13485c312ae08fc0d145c382d60dcc18c836b0abe235c0b386772436067c46c82430302170a422c37306d644f442249578ab220ec2ee8b1119664a7c309884f034e21c2221c44312ae2352508c897142209b44418505103124460b58a190be21ec42d68897142217fc4888a31146e141434988210ab220a251bca31118a20942ac850b11ae224434a8403117528c627c84ff104928662fc874989f613e446a45f985f205ac2fc8748942309c444b474986320c7446a8751118e16743bb855916022c143a445f985f205ac18e85f90d321a6c3418751118a22ec46c85590be618346dc873d047a125c13f49e98be61834659497584a225d200ec85d113e1f8c4568255003926e60478c8a803b023c00e4993886a1fe24c4c31906362cbc2718b3e92ef0c6418d8d8109c635e24b6c5d709ad211618d831f09de0c645978845167d0a86013801b054125ae46a88cd12af14244124911863e0c6418e921d09ae3ffa44bc3731cda1cd42eb855a8b5b08cc2d6873491170dcc18f836b1e961834744484589c61644466483391a2233c34788808ea31d4446b88d50d1e220a3e7c7cf117a22fc34588ba8f9f1f3c46b869711b51f3e348868d11a91f36306877711b21a0c46a47cb90b61a2443347778eee1a1c34c88dc8f671ecc343869311bd1ece46c867d11ad1dde444867f11091d8e02b87ea8ea31d44443868b11091d4634c869311b51d2e34c88bc8e9336e4306873c8c6b071403545fb86e634aa2e6c6db0dea1c643a544a9913a0e5444544438a02141441342a78a36208a14dc4f9110107ce751881882d70dcc00d816b053607cc18781cf26320b1c2af429b82d60a9c0e7829a854f05ac1538db8857706043a481dc854f0a6c0b580c50b9a0c6c99992e5063635b45a184431de62b4a14dc0c505fa01aa0f9c29b00d605ac1b982bb1066)) (q (ReplayFast.packedGroup 6 0x3440ab831b02b2468473b882911a2141446b415982ae23240488159117e100c44a832307f2229a0acc15702b22254204813f0fd505664648091069a0c8c45385d90c06145a0abc16b02b203441fc817d02d61a4c048808d02ad05f60b58693063e0c7418d91a10bae39dc20387b3114620943f388cd07da39a42e582590bda05f445888710162081c16c82910e6e1cb475287b110c105fe44c88cb064622a20abc403112103460b582f90ea1023646283231145022e046885901161f7a048c16b012203443d9876282a7221c33c888281a3024412e816b01a20b34087c21b11121a1444140d1850603442f8831f063a055c141844901a2101c2ea815302fe043c074825d033e05ac1b88319004a196430980e505a217ec48542d1995203b463d42cd812209740b582a1843621f2141c0d10baa054c08780e9033e0dcc1b5865d0cae3c2442e415382fe034408780e9003600940a9409181a21ec4068810f01d2006c012809102a747d4055409184ba0a0c0488857110e034408780e9033e05ac18f8319063a0a844b082d31cd2176443c843b02a50a0e068822d8baa07ce2d689e88123034408780e906e207cc2008457045a043c074801b02fe009406881f3080202ac1b88457063221944538091196e10dc45f8473050507ce0f9810f01d2034411682a186e211541fc8456845b05ac0cf831909b107ce08781390fd505fe3d880d082b3056446b869d117d056634986951175055611691b112dd034612e816b0ea207cc08782a102aa21cc14784fd004a03a41b880e502d60c642db82d11c22204c0688ae913d20b342f0815882ab07cc27e844102fe055410485e113d107ce12e816b0ea2097444284fd021e05fc22589e90bba21fc28a84fb03e505fe08780e9003600940bf844c89fb09740b58777110605ac12e877709fa1a0c46c44fd82d609743bb88d482b303a418c831d02b2177c1fd83ce859b043c074831f0632006c18e8025059a11243208863015622940488adc85a3043c074819f0632006c012865d059a112443180ab114a024465442a1821e03a412e819f02d6006c01282d10eee0a842e184fd0c260adc8ac80ab02aa23522e1c16b04ba0b443bb888285430a847a142d184ba05ac18f831d1cd2174416885c3110a17e444342d1821e03a40cf83710036177c22982d10cb9174608780e90fa211ce1b8802501ca11cc07044fd8e921a3c34188de82ff043c12e816b041217844f4877702fe220a226c0ab0782043c074801b004a02ac2ef825d033e05ac32b83fb0c1a0a843fa887c889703a41b88319244a4cac56d415582d60c6418e869b0d061a640aa85df079e112445d4155821e03a40cf8371003600940aa865d00d20ae4072885c85a30ae403442838632027c65b4155821e03a40b583710632114c1688155060232a20aac0e906e20c64012844b1c220384141844d02aa2154048886a82ab0a3c0aa444d900e024440442d186e203a4229831f06320c74012865305a2112c2f98e111cd219040708ae910220344438444b9152024443342d1863e0c6418e8add12210b360b5810f04ba05fc44242b78bc2184c15b865882ff03a418c85fb00360b2c0344159914a03a400d802510c602ac0488319196e03a41b8802501ca027a0a9c091196d043e0a9825d033e05ac18f8319021e13442ee8750821f0b340a9810f0f9a0564168825d02d60c7c013801b063605cc751844b0d1e05fc34d831f06363a8c22684fd0ff5112e0a987cd02b20b440b5844b089a16de36488bc8897054c22042cd82a60b32167c31f063242720a9c10f033e009c00d815325ba02ce18f83190165086e2db869d0d0e23020a9c7b102d61f340c782cf2342043c0a8815908620b4410d86930d2a218445d88c50ba225d422583ed0e66228c458877107320ea2087c15905a2054c3b991e3021e08b23b9c153059b1f340ac82d104ba067c0b5875102d6113416685e11d0e0a820a9c25d02d6054c3a881530f9a0564168816b089a1d2e364874b11751b2634e869b11a913f627d88b885430a84460868311790a8634d868911b9054e3e6815905a2067c0b584fd089a17540a982a1018e180c40f868910550b3e1688159089a1f340b58e93059d16de46c868911750b3e412869d103d0a862f88159063e0c740abc5ad0c81054e27e85d505a2056422682a1096a1f340cf816b0632055c2db8aef0cb20b3c0a941578baa17c418f8319063a190465980c70c261f2c0ab8d3b051621b4344887489fb0a8425a86c90ee6145c3b98895063e0c6c75184fc8ee705641b883fd08061142364c2a10b921f340b586950d26056421882d110c222ec1f6844b1162228c1cc83a90ee61b2488084070fcd0a863e6815905a2067c0b587f9063e0c6422682a1256e1fee45b869b118d0a8615088b70d3a23123fcc7cd02d61fe4464869311891fe60cf831906251fd634088888f9b0564168825d033e05ac44187cd110e1d4412e816b11061a4443e836b0806463a3e6c44d10fa1a1434b8889110a0444063415982b21d8e12e8883033e0c647bb4159833e05ac18c815909b30c0c707415985a209740cf816b004e006c0ac84d90cba0b34167876302ea17743e686568ec7067c32e82cf02d61d8c41e869910751d8e18c868d037a06d46bf468d86321fd46a544d982b2110612e82c98ea2) (ReplayFast.packedGroup 6 0x11e41e7830b08be09c427c88ac879f0f3c2b68881027e1f921e7cd990b32380a191c5eb117621c446288a30fce22c446682070c16173c25380b108be38ba150c37106d611e448f807906c2166415042c5917621f40fb881e854322ec34988d884e319dc45c426783e2031c0b5810f03e2127432e41f185420e5409685f10baa1ac4281816b07f20b144f48b110646099c1368271011a15640f8829d00f10c8e15083950d9204b20f8c323110620940f8883a86471124415868710310b161508395025a1ac42d642a1858a07cc191816b058a17cc15082eb079e1bbc5888ef70c650c8e16285f30d4a19e464c801b004a008418d8e6109a10b1600d836b064618dc1cb86790a321acc162823300860ff42048ec9257611a493885e50ba6206228cc3230cf215dc28c8c9909a308cc26845198aee08ec268c1a30ca50c8e0b5832309a205aa281c20b0c260b12268c205021d11ce027817a88d3177418f8319004e006c26884d70c9615647fc42c58be21754659429f858a0c3a14ec62f10d20a7442a428f853e1fc41478854853f0a7c14587f288c739840be41f38baa1a940f9417f86e20dac3358478811b08b4378808d0d0e05fa230c105263111260fb859e859f0b3c18c802700361cca096c12d045a15dc28c88d50a06233a1fdc73711b50f3e119823d06210c8e33f88dd0b6a2362185c30b1182118440b430b8616203c22f880a8617118c23488aa825b1aec185822d094604b2185c30b0be60dcc18c831d0c1a1a2c35d86a70646177c22491590cb60fec1e743238d761a9c0b58473061608b40468699064511ce28f84728d170c7c18e869688e70c2c19188850d160bac354823306210c2e116851908e61bbc021823d04662354396830b0bba0c7c18c81f703ea209c34e883c8e5b0dac35383968a3f08b428cc31f0636147c28385190e5a2092239c22d0d7611cc25180d08e6f23542a2883c8e6705b4189472d9d462332239c6af025b006439641278d5e006417591d11c620eac3ff84730fd604b409388148a1f0dc4287472d91ae146446d450f8bc6143a37dc32d1cb648f2377c5dd13d11aee1b58396845b0dac1cb8891045a1aec449831f06361404751888e8d7708b413886bb112a1b263588e6c8d7708b40528891111e18842a384f9111908b6448881b0d76224c116889500321aac2bb8505111d08b635d889311221ac40b5822d11321a1c10288768d77206c28d8890864722944498323118d1a760b3932c87f73a7c1fd4697841217842de429d853a20c234ac60d0baa3f1a349c45f11610a863a5887d110a1a5c441410f821e0a822e1c5c310551a4600d80251eb91a3e11d8247061119fe34786850cfe22f2347c95711751a2e2ef89e88cf70c7c18e86530c6617d42bb85dd1cd516d633f8697118115de18f831b0bf613ba2b8c5710b6a23622b8c5710aee2332174c2e9016a298a2e1c5c308c6200a33cc24b047e32622e1c45b08be170c40e467788b6117c2e188ae8ce7229c2a088a28ba30dcc58b855a8b8f171c2e8422185860dcc2af82208ca7110c41188cd0a36233a0bec17d0886208a2fdc373003600841b580250636399c73085828bf3140441e45d98be217cc35d450d8a1a235428688cd09f62312286c50d09f2140446345d7863e299211cc23922e1174612b916d22ed170e18e831b017a0f8a2e0c31f063216fc2e085c909a2231a068c0d10032221a0a9c01902a6237a2dbc4f9097612fc3f288a110be023c649454786e60c7c18c85150bae059c49545438a8620fc339883a8a87151c2a285431191118623088b48b6b15bc469452d8ada212a28bc8c50a0a230a28ac31f063225b20bec17d0886146c46644fd805a40ba141c41f0505046e07a811a89b30dd487a415985d60562087c485021d12be0188a2a88e306dc8834457863a27d2226c11512790f2698f83c8854b0d4c29642a385460a92225c38725c5074613681d08883124488f443b80724902102c5d504090cee35784708033188400c42e586b612ba168c02d0df502263878088859b0dfc6e042c9837e4baa141c5b51cdd046e72b811a84bb00b48264255805e3c2a129c0eb1e39067e07d923482c307040b040a5863e0c6c7514019833e05ac345825502a6006405282eb112e0c420cfc25502d6054c00c80a505d60c4411b826902fb0c7c18d844309e6233a052c8dd0d16236200cc19f0806067c1fc825502a6024418d825d014a00640bf88a910ce468473b83ed080e20ac46988b50fda094c0be425d84aa067c4c385a7092e39720cfc25504da05ac0a981d1033d0956068816b04aa21f4348888284ab0b24068825510ae2eac06883ed10f60fe443c8091064621fc8d0888b1032101c12987dd00ae1bba12ac7b10591067e46c86911181055e0b3831282a705ac331815302ae19da0acc37306e2091c172840482af19fc33c88da82a7198c0b5815302ae0fe40ac80a5033e219410dc09106360fb42018407116622543f5832304aa23248d08e77105205f446840a587f20824052419f82d619e40ab83f902b2024418d886107da100c20388b111221f9c0468255234239dc41288cd02fb015c19d86ee82b3229c33c88a282af055c33c867b1175055e46b8685117d02962f8837306e2006c01284070bb632cc30f82e5055e440c052896e82a703440a9816a81a3))) (q (q (ReplayFast.packedGroup 6 0x2947388632824f0064048808b06e61aa41b5858302ce2334046864b06321a3c64c80430b262cf2045c08d06e6157c2ad808b1e9a194a045c15706e6023400c80910302157c35785f306e20c7c18c801b0042009418d84ef1cc219a4124823f046e32cc093845100ce099c1108cb7019a022a0c0c26106e6157c15e85d082af027400c8091072a1ae206fc08b04ce32da063c37306d6160c00c8319021e07ca046c15701be055c0b3809d003202441b8831f06320c6c75188cd10720e5445c80c7011a397c46890371142151421a8dd682af0c7418d81570aee0064048831f09de19b400d80250042398412483e3046e08fc0c58319013a02941ca80c70cf60c4c72f86c1081e03346b78ef882af14340ab865282cf072c18c8181040a110c18981670bf220ea0e5c20503963d342214221813a006c012821b81560ffc051412786e6177c2f1855a8117022c09341578632055a0c0c181040908360e38a5c840f00640de868c840b137428641f3837e36aa0f8c0190122192c18c8b1d163e32620c0c1b30302072e00c809106e60c7c18c831d06d6110c2af8db90bba192c0b481cb227a17ec64c86a91cd20a7458e41cb8032024433c8989193208cc0d141818366137400c809106e60c641b5831b011a0b3c25186c104d2068c0c0858512ee06e46e784e31bc5054e2fe8cb2825b04448f3410f8ae2213c2b8852d10a5027600c809d0121034600c80910cd217ea02bc10f0fd5006602b801901a202740a98057003203441b9836b069a02941ca86c107fa0fc40f892c703e604b42c28435039504b6096805711ae232427c88d083e704b444f88a309f222820e5c1cb00ae00640688153072a1b041fe8371206e063c1b9812d0ab60c6c6ff8ded17c612ec8a592a9054d072e0a98057003203441ca86c1258e0d3405283fd07e207c4204812d03e6081c21a8205021e04fc0e54207914622842b7884683e7015c0f988d6840b015c00c80d102a60e5436083fd06e240dc0c78373025a156c18d8deb17c200c483541f391a215bc42841f1863e006402b80d10d7a0c7436085fd1cd204b433a88b7117621f445f88b9095222ac43685c90a8217b42538399040e182414887c4839704b400c82ec82a704b40a9822d0396100c31941cb80ae006406885d9025a0c7c18d86c10d7a17f40be84f309de08fc3348cb282fb07cc51888cd0a22208a0a9c057003203441a6809c825b015c00c80d102a6145409683950d81054e0a98057003205ae06884a30d81054e02b801901a217f43d08373039a157a04ec36b241900660b586bb0396031c04e816b0d7607c402b81530032072c35c82eb063608141618f55061208dc738817c840b0dcc18f83190abe397a0f8c09d02d61aec1ff8057063e0c6400d802503e2178c28780a30d2208142e88e5e840b0dcc18f82bd043e0b020f8c16b0d76031c0e5c3fd0139054e0b5809d00ae054c46d83fd0d75054e02b88d702a6015c46b80a5039505ae04e83f907ee04b2093c7f701161f5c04787f0821f1f9c2a087e281bf0b3c063409d813a043c175801b0042009418d8ec3061208dc1348462813b037c00d8025013a042c055409d81be07c400d809d057a01a206fc10f05d6015c00d80df0d5e049c00c88a702d62194881806882d71abc00c8057043608120a9c51b1051037e1448153021e015c1b9837106d611440b586750d5a0c1c13882c305660afc12b80df11ae236c106851b105202940d181810b09037e15f82b305861ab433a837108a20a2417c85c101be097c43183fb199a031c047822122ea1fa212fc67506e211441448319055e21844178855041a1514304866d1bf2333412f80c704a60c4c9a08d1c855f0c648bb87bb0e5e1e3c8f8863102a20c4c2a140df914a216443580df22ed095e15785c104ae2294451883510b221ac2a291770c121e9212bc435074e22f442d917704ae3a0c8f942af80ae229c46b88db10ca0e9c28d85c7105205440d0426784ce229c3ff8437117d09c60a9831904e246c41894271821e05ac35680c684cf25e44c987f6841b07446c885931bfd07462cc858b1b25072e28088d082d7015c0b581d10f9d054e08782eb00ae0dcc0a9855f03a20bac00d8021004a0c6c0e78309046e118a0a9c37304d206842af81cb0611043e02b8153021e1adc102c3950259043e1b5810f072d05662f8837306e208242ed8cb30c3e0abc0ac896e821f015c1b8815306e61ae42f8810f081217f42bb88450f42081410482af0809081602b88450be20dcc1b880270036081476481a1047e05d465982b10c3d08160f88027003605cc0f985b7146223320f9c517104107c600d80250df10566136801b004a4aec05485db02b20c22087c05702a61ae41368153061208f42fe815880af015c0f8808d018f0c7c18d850d1d4618ca046c31f06320eba02bc20503e60dcc1b5831b018e05ac0878395080e0fe41f6822d011a39dc8d08583041a099c40c87dd110621ec44080570ada28ea133c687119a142c412420d9056142c46940c7818e17c40f8831f063a1ac431d8043047e08cc1b5839706e20c6400d83f1081215dc2fd81a308f2083416285e5104a20ac2e183ce818f140c2ea81f106d6031c13386b1072e1e841fe83f1081209c44608889027e1fb2138c5fb0aee0c8c13888b709f222e2138c37106d6) (ReplayFast.packedGroup 6 0xafa18ccb9526822f12185c24d048e048c24143098682475c2bc43078dea1c6498643058722107476e81f10a6e04341dc90ee860314bc7e942ed8dea1862175c2fd04a50b66324896924510b3e14780c5060201e2164c21514510b16126824702464a9a161c5311d350b0632783be84c31954088897e844f098411342bf8c563b92159c0ff055f01ec6b981ee854f0e4489f8edc8543030c0cd429d8faa0764992429b83ae06aa148c6df0e0a465212bc2571bf50a3e17e935c851740940cf4271872244f472381ea84d3070410a86270559099e07d8d0284bf03ec4f2425b81f603bc5c442598c42340a12bc115022e439c68f425183e610ba00cc0191fbd08b600c8e0c8453006452d40b7803202da110c01925fd050e00c81428413006461742078032405a102c019266107de00c8ed083e7006430741f1803243ea0c2c019030907be00c903c83db006471d41eb80320dda014c0190051072e0e186b483531cf490f418d9fa24acc3a68505266d062e70b8fda82d7075406dc2770836047c80286db0dea1c640b580da830f4abc22a418183ae00140d5417f874e10fa0bec52b03ae06dc8cd841906ca4aaa0b5c00d0351059e7d28f7a82b3187414241578e16395c0d741538e3236a2047c77f0dd2023a093c0f11411043e01783ac81c34cf480840df85d61aa487e40d18cda09ca063c2ff040502ee3d583cb021a3dbc182934e816b14ac0eb92a31ecd02ce0598999134a07b44d840b3816626540f7899c816707ac0fb89a88163239c09b8133025e23a2054c42d1e2902962f1839a813b04348768423012d026607682c8812f006403d8039207e03846b9812b1b7a02d405d90030452028a048c5250b1e390a047c0990006025a046c2cb22b5022e6de8ffd0255015e00c8187031a00a2013c0191e822f0c13f4025832a2e9a010c35d188900761c38357068e4d2c1a2401b8332065c6994019803616fc00c801d0a761e8401085770bf6009446288c30b3225da012c01d0972006a010c01b0b7e0274045801d0a761e8400c80910d5a1a94269801b004223242e788a68043006c2e585c9113d007604580190122008400e86a50bf50076010801b0b7e022c2f8801906e60c6400e855b16720344659401d81160064048837306d60c6c13986ab0039008604585f1013a00640488373063200846f18b3d1932156c201801c80430094045801901221a9418f831b09de043c01092c702f90096010801b0116027400c8373063e0c6418d855b1b9e0ff427784e311a2172c4504021813a0e5400ec08b003a0dcc00d85bf013a1e842af8845011e006404883fd0c02174402b401d8116006404886b30119006e04580190122008400d86a50d660234441887f0aee0a6a00dc08b013a006404883730632009c00d831b011e029435b86ad0bf60ff41f88159004a019c2af80b3003a150c0ba8dcf1bc63ed46a540a58042221c04585f1013a00640488371063e0c6418e831b07fa100c2fe83f108a221e443e86bd10f60e6421a8e690bde0ea46e58b33166221a43b68cb30c121b2c06884e109de2202047c08b08120272010c08b013a0be4010825904b6094404780a9014a10242a387e70fc613e43f240a98116027420487d8811f022c04e808f08121f6431687da80430be4045801901220c6401086a5011a15dc2fd80a901622cf2054c02105f2023c00c809101161ac428186a50be2027418f831d193218ec1f880a90c5a0a84033828e8153022c00c80910d4a15dc17c808d02f9023e046808b003202442f88373063e0c742ae808f0c760064048808b06e602342ae86a5063215dc2fd80a91bc602c60be92c7021d02a6045801901221a942bb808d004e006c0548171258e031c41d883909f220da054c08b0032024435285fb06e602342ae85030632478c103829d1076162c6d5408f80320c6400d8b39246244cc1038836811b022c2ea85030be2006404887a10c6e07c42ac868b053900860108209011617c42ed8cb30c0a0be404e801901220c7c18e840307e21af40bf80d11cd2027404583fd08060fc404685ef063e0c6c277837108a2006418c808f1bb2374459d8ddf07a60f5424488b910da139c2708e2c811f027404583fd08060fc404685ef063e0c6c277837108a2102400c8319011e138c26f84e5165a37346e5848910da1f8444e82d9016249ea047c37108a2022c00c831911a2233445c88a110de162c21a82911bae21146d2408d863e0c6c277837108a2006418c88b3113622ac45784351b96138c6ec4021811600641b98319004e006c1b5831b011a00842af80b3011e150c0ba92c71b9e2f3c6a585851f6a378a047c02102f9023604e808b072a10241fe805780ce0096012801b01520dc422880190632037a00ec021011a049c04e808b0b4e1e8400c83190036009418d83fd081202a400e8bcf17a22f245bb80570ce6138c047885e824f0064048837306d6387a046c08b0be2006404883190bfa2a6c6594021811617c400c8091063e006c0108025063615dc73084ef047e19a40a9408b811a022c0b5408d811602340b381f1024e22040ab82090416217c145886e82af059c09381571172023400c80910c860dc418c836b193227a42fb8edd11a622bc22f8b3682af0e5404e4127811a006404886790bad022e046801901220c6c0458679024e)) (q (ReplayFast.packedGroup 6 0x2d9a12dc25b177e03b45c744f781ee13da350c4bf19c91a3e0878d5e8b03124420e8e9d0b02329c347469da0ba34520abc1970376055a34dc10f1aa1198608a928a8617020418545cd8a564b821acc1f1063a124429a8e9b21e102a601e838f06b20d9427a8dbf0151110602380ed022e173486f434b84aa3f648494081820e108c040838d07c212446e186611dba421467f430b871a0f8420e830b08821a3c0f58eb905ee0d2c091824920d11a660ce8d1e8d2f00bc0168c8a8d2700bc0168c8e8d2300bc0168c948d1f12448d3468d8f321542267c79d00f102a67bc84cf01511a2e07d80f916e919ce08e86728d0f36fc264c4c90d15110e1ac868722f90d961ac84428527188c1b2415f82be0a4c7dd468ba0021342344c35922fa13d4343cf950d07014c7e4404b81f6179402542b388520aca155d00d1d7a425a09ac077006a106407782ab0fa63e8409a8e648d030c3c32e8f2c8cff280403389468cfb163c94981d90f461cac72a42e181f61224170429d8b1e0a72334c195097a495a170c11d05c23652333c6e325dd047e31286271b2103c6078811f00ee44843c890388353107c0d445719cb64a92252c4bd0949149e8c287d285c70d3c92c4029868e007c0144037806e19a2111c2230ae108c670c876e809b3c6c8d7404b8706122420b8ee700961dec2928db68097047420b8ee701f61dec3c28e1d0ece36dc384901b009601c42368527028a013433382e3046119ee0d9904e8cf33c7c3a64677987e03b4607467382322d62335c599124d19a6260925b0659194e29286fa83ef090411f805503ed190e1c1863b8b3212ec82381d512421e6400492748c6f42cc36d45f9862a17e47c14633869e2752318c0eb1d6d18be18a85f91b29187e36d80708c3b17e43ea446788ce371a306c5990c19119e3e18467212d05760ca84bd02b9184e0618252839707540e5460f83860b42306c4bd229d182e17e928c8c130e0c20b817b0012002c29481b903aa3e12302c3a7161e3f3a301c4bd0976352224fc49f22a115ee27f857a8c034a4c3d1872b0b3249fa2fdc925240117e6371876a8be70bf40e2898d0f461cac77e45ef89023c32252c195094917b61c290588bd716444be45e5823a36b481284f684cb138408881cf21d209922efc30f059e290a05ac417062a16541c080b485533c9c15445db832643522ecd3010e45175e4ef8f8113f9155e52985570bae1a6c3448a888baf155c5298a4f0d02292a2e9c5d50b0d17461ba8421083e1cf42ad45cf89c6288a26dd29709b5172e1b6936088c703bc231450d883214322e4c59324d50b6624f82d885f706e417d40a58bee0292202c4c50809171e1e092c48b87116c4af45c183721e4a172c38705c90bee2c782fa8b7f0c547ce45b78cea25822dac5951c5115fe2ca857e8b570d5457e448f884e123a2d3c3850d85089611281dc84130154104424f8a5e093a2d1c3b51fcd0b9e2d485b30cb5092e11d824b0345077617381dc8b3f109462881171a11109608e8119181d085e21282168b0f1ec4301816e8af3005c9304029817200a226dce0b23d6136a2bbca1f125228822b8c3c7014d15be53c8f3314ee19f452241dd9cce07742c3456d85ee0bcc2c3455794a629d4538868314850a8e2ab8a05054628bc1498a348aaf0be45138a0481774c8c05d4547836a38820b0c4bf02c115161aa8fce8a87019c498454186aa43420b5c1b702d514b607c82aa8a3f030c02393588a3724bc03389c68503382c8f582808a3301e410a8bf68a2f00e407f80688a2b0d5489c4511869a017a0abc037029a168c13b81568a1f045c071806713451436077811707061224285925e82c305843e9450b8e021bfc37a8e1d224d1426033891c8a0b123408b91168a070754280c11d239d0aae3e9878102fd08661d3821881eb075413b81b701ea0aac06c873e86570e9425a832a89ef122c919446386fe013c23144e7836e2682272c30304a50586724816086ef1bd438c837689c3073c8ed4089805e022226fc4b51f9902260c987b704f6022436e4271863a09c2044c08900b1134e181848d0289120e017894088c7045c0b343ed87da1eda217c2391d1e120a17fd21b163610bc2d584d684d312fc0b040fd869a2c82063c19501fa031c17f8efb04d1093e9b185848443073423140578192088402b824e89a341c40f544cd89124312063c59d018d12e67a48078825f04c409789da895338ac61e405780ae1612253c03121620ca2241d07702e911a61218e711d21118e2668e4488bf397c011444980ae13da221c3b31ea110fe28486a0886f11ec204c6cd1e5d101e892875a86d714cc1b544058a624a221e9c3d318e9100e24f8d3887ff27ec85440b7816e04aa1fec41f08a10fee75d8eed0c56497407e932087f3041c21192c908aa155c766901287ef3aec7864025833200921f6d16f0dc10f5610681c517350f4e64a8c93040e32421e7c6cd095d0f2e29a8e9a873706641cd43bf85fa06dc7784377836e0dda1d6c31d11fd0ea60199082873706545b8418b809e062a1ccc3070db50dde08b827701da4c321b9c1c30382247a1b8c0ff201503461c880d0863b0e4418e436b884e07aa1b2c62b00d50d064b08dda86474d0403c431f8852126218ec4270a6e07aa15fc2bf12c6111218dcc0501fe306215fc62b160e) (ReplayFast.packedGroup 6 0x2e3474d924f03aa490c5de40f3905e190c01a880f05c62ec41a784bb059a3f3c06287550c46165c24085270aa2148c29e86b501e62e1a407c643069e2092321c38f101e2ebc3218bd6901f203c417c63316e5203e171880e905701dc075811707fd203e01a804f17660d3c25d880f065120a65ea8eff17ad209e24b838b01fa11ea412d2d9211d208e1a68ff6904314a43048417150a03143bd8f3a903f0c3c32e895c903b0e0c08e8489082e297c869481b83aa3b8206bc0d71a390eae1d58a249033122c4da4813896a149a408c5990be503061d380c08a1314244d0418b80ee03ac0c547cd8a521f32407d0230e9918360d0860c90170474928438f90220e3c5e78bad06b631140508bd2871f0e3c1ad881316fe203c405481386b63114409835b188a2c8440bc609102b02845f5481396e6031407c83a721123e6c3bf48119022462c5f0481186b62c841ad8c4523162ec45f28bdf023a0c0c13e480f877a3e1a405cb2117cd02060408580901306dc06c86cc900f053484a4037976e00dc5d34803926a1d32400c38b0a5e09ce1398469004d037e06f81dc8fff0e2c29785831d2248623fecb9702d62faa3fdcd0f0fea01aa3fcc27719e11fde94b815903d51fd63158277141a019c4a941cb8b32072a06cc1d501b11fa60dc87e88fe706643f5473986fe0c5c39c85231fed1fc66c88d3f1ab117be2f787828fdb3d6c82b47eb837246ea3f4c1d50fd11c6e23d83751b5d126e0e1814d22261c6c84a42cd871619b424d82cc8b8316642e047e983fa1c9439187270e32387475f8da72271152631185970a9106be21181ea8207040c0d744d78bba12ac26b47e78a5e0e2c0f5844700ce43fa09fc0b111c204fc48e425184a207aa140c241047a04ac95c408b8a5e0e2c0f5842d040e01ec07f828101150c361c18e1d0ece01c423681d30cc60c32045d2390ada022a3f2c27b1aad1f8e1bf8a0e8fc32f8c13d8d5a8d331a645f147df9ad209ec5f8413f817e04fc3ec47dd822e047469243ad89360eb23edc5990b3a2fba3ddcd090b322a0a0d7c38b035d1e4e08e83bd0dfe46523bec1d50a5204741c180710db63aec823879317750e5629481d50b8a3e7c5eb871f023a0e0c753427b808e09ea1afcba1179616649254359822e0ba60778fd50efa134a13ec59b1f5d04261ca89be82070e2c2118109020609f43dd42bd8b320d62158c0ff00f60af415880a305d248e213dc19304f630f2055c0ab06be47ba3ecc8ef135e04e449147d7837227423e8c06712011f3e5e48bbb0b8a47345ce43ed83720fb23dbc1d50cfd0ee6181862323c10ade181859b0a0509f62498edc83df33cc0ce8ca082070e2c211810300f63b8c8208d7303de04ac13e920b049a0ee43db80a7249a128415b47cd837e189494d47bb89260e2c3dd47cb897a06f458c47c58f3e393c7ea466784ee118a166c2cd1b420dd43b0866708fd0ace1c882b28f770c743dbc42307724d4a29cc53906691ece08a8117023a2e3c8738bde8f571b6c38c8e128f4b1e7415947698d662e7a233c76908cd1ad61c486b4892b375c24a8da48f431ccc698479381a62e2a3c8d2031a291e3e9018dea8bcf3f7458a4337885610b439e90f2845f3fec11785e7066d1e067bc8f468ebf409c781432f8712115c197469fa1b21b6c86f4669838a27620e3c4c1065a071c94c461d9afe1d7c6bc4467870a119a1acc1c30cd1025e07f809685ab4ba41ac426585aa09922e5c48b0c390b9697482e486930d5c1a44081a5d202022e4c3750b9502e61be85c8802f005c05c469780621a5a25bcdbf096d02be18a80ae818f0704063461d8b2a1a7a2bec3170c3a10542be47778df2361232bc1f30cad1dce746866f0c2e1142399c3850e6515de2b791ab0aed1dc654a87888edf3b4c2c6476d85fa07040fc436381861d8a009c363002506c6083902b036206cc13a91cb002e438a3b1c02f008e064c7f541b1870a14ac0ed814d036201c23a8c11d022e33ca373c289022e03b43738e590cfd1d2e85686da8e93164c29281c51d951b4636882008e8b00c41aa84388e6f164c0e28e55248a39421a4c38706922ca400a90568e67076c71e8f7e84930924278913682bb12ec75d874f02ba4b6a397c4a1238d1cb60ec87d5064b4184545415d864a188497640d381da034a000c1950b26070c0ae8001126505760ca81d90b26070c0ae4715892625fa2d3c1bb0b4d054e0a986da8ca7163c32945a7829a169a2bec58f0a4a076402787d50afa1b74331875d22ca11e237dcea91f051be60278fe282bb24cc0fe800902ba1c921c6c38d083a07aa378d27f18850b0e86d836b058607aa377cdb306ee345a2e6c7ad0b991b9e993899e8d03247c6fa86270d01047e03c811f01891b2e21186ca8db3328404e8cf282bb1c340ae4135874e04d2365c10708a91b2638a8cea8d67065435946c380ce485a233ce1d08cd1b065af81d91789117e01686e700bd087e0e4908d0216087c0a7845f02dd1aee0d08ece8d6f368c3ce8cb48d6b10a40f546b3829a06d438b46af83321aba358d21f08a102e687691cb01711abe01686d88d5b042c5bf4521866212ec0cc8045250a1482355ce4124c61b82183cebf1e9d0abe2608744835f108c08182ae81a709dc08b83070db6437c004800701a606ba353cd771f0d1a963398b91022e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc47fb86cd0e9a1dec89c8329096a39142ad8621039e06641338078848714bc1c581eb227a2b846608c9f01ae0d447fb90bb191d0156112808300620304121918b00aa330a121c0c10716463c1a6918b010608940188383023a283c3f3805520160e6c64e422584d2089404180c10716030c122824b241a090c29b92771a3509a6060852f071607ac1128083227a030c122824b241a090c29b8b451b1e37f406b859d06aa1aea125c031069a0d6c7eb82a11bd109161c5852f079d0896041803101370304297838b035e462c8c7834d013501563f3838b231e0d348c5852f1b363fdc3a6805481370e2c29782a1261641748c38d128107020c04d80c1040e0e2c2978497164246241a68b7916de3fdc16681f1022e1bfc5c18b7b16e603bc269409b8182020c04d8b7b018214bc1c581eb01062df408e841709120c3437f822516f242f45c185c916e64944074868b2016073c72284d721fd089608e8489082e14bc1c5838321521b7c3c5846d0cc60d3c6cd409b871614bc0d7913d16fa2dbc1328b7502d62dca041c0c10a5e020c1038497164246241a6809b171a045c91681f117a9026e590834d040e0e2c29785f30e9a3f3c1028b8f105610540f540838182020c043809b225212141c5920d044a090e297838b03d61054894848501f214b425a8e450ab6073c03380df03e63ec41678954844b14bc1c581eb082a2f7c5f28bb1023a0c0c186859d0dfe051407480eb20162e3c0d08bc1085a08944ef409b869a0d6c4144087871614bc8c581af171a2f5c03b80eb0eea3ada013c2df09e6090c0134083809e0304297838b227a020c0439129069a3fdc0f5870b0e9a10547e78bb11546026c41586dd171e1d7489184dd0b924d245df80d704d22e8206bc1cd066d021e06084a3090a020c0278339071614bc0f58273082a312c043834f1fed026e80d8bde810f1bfc3a6877b010e0e9c3e984df0879021e18a8bb117be2f945d0901b023a202c36d92bd010e0ea2041c339006a0e2c297918f069a3fdc6cd874d0fce015602a840306560c0202ac52f071607ac210827f04e6172412282431c8a12c4041805500ca026a060c0d704960e2c65d80c105aa37745908fe1069a373c985869d8be61b3216ac02d0a3e0a843ed8dd68497030416a80d70496326c0cc8599008e3f843eb8cb48be70e444138b2106ea208a21bc353086d0b56060824b01ae125c7f082d5005a011c06185f30c8635e46828dcb0332045c7d48e1b00b1190e06183532616417416686d319da341c687870501f20e822f9c0c30c8635e46e5859904f617cc6a293411b45190e21483910beb0d4c1d7c90d26150b5624b8391083a3b7416a83af0a2733b468281990b320d4c3f443af8eca41741d2924f06a6368c3da8d788497035c1258cb90706030402383af19351026023819923750ebe0cc85990fd5092e06080d7005a011c1258b35166e35f406181990b32016436786cd0da61bd470e8705203e34241408dd501f20e846f08c45069a1fa2140c38b1005092e06080d704960a04016864318890a061c18047052e105c7c9838e8497030406b838b005a127412582810c864b2a140cf770706011c6d686db0dea1fcc30c8cec849700b414081af05c61b2c29a85f50be2092c1d7851305410e3e28f8d7c852f35ec6ea83cb1bb5035e060838f105e035c1aa88310062011c02e86cd1c3a125c1c58fe1198a416c23d84291905035e417838f01820e2c01884971fc20d542048355052e035c34e4297a0f637aa06bc2972616417406b86cc8d3b362483c8d908813125c1c5841d1dba0b54419869d25b21022419d05d19e920be1c780c1105e334c0188355232220c60cc8ca2905f0e3c060838b0a6e2d345a7835520ba41ec6918df910071274171471b9bf236441e58e008cf30e441a8871a871f0e3c33c80c11fc2200c412c6291939200e24b8355072218a472984bb0e9a3ac423d8117085231da33cc0c102ff0d540bf44af87220d44257871b0d990e3e0608803071e18a4650438f90060e3c06086790c52327a1dcc48d0771200e060838f1006481c407c6291b1d0f3e6d783ce8cf3105c1c183150cf2394a401c53701811f6e1a6918e871f0304314838e8797030c08e8dad204a4af20f3c35106fe00c402390f10d960e9431083270eaa1d343ab84811c3a1b5c037913903ce49ba1c7c0c1071e1f6c56b8ca1193a0b941e547db8a6e361c58682e524ee33ca321c34d054114f685286db1b5914de018847386aa0a821c7c04301820e2c1c78ad71942127417183cb9ca6200c63b438f86a205fe93e930a81e70d4401882a081830e3c0608bcf16ee2f240798bcd02fe2f2c5d68599009e0dfc9898b8b0be617145dd9341173905fe5e7838b0a52125c5e4837f15362a741718bad171606e406987ce81e70e3c0608bc9179e2eb40798473179503ce060849d16ee0e3c5e4838b15362a74171818b171503061c780f317b203045da849716fe0e2c1a782cd17de1f6c1e58be11f9e1d4c727874d01f2123423d841502fd0f2e18e8aad155607c416a853517263a6c92781d52486247a060c0f317ce0e3c5ec804f16fe0f2c0608be087970e2c5568aab093a0b8c0c58b9285c706bc8788537079503ce1c78643063a03cc5bc8baf0b3212ec1718bd50fa61e543aa42e3953e2a840f882d50a6a) (ReplayFast.packedGroup 6 0x73499990ff04a201f41da8e95073e00fc25190bd05be11a42f48057081d04be297838b03d61e7401c82ff1c8a156c128807d076a019c05541018f3a0f0408690ed093a463c805840308b20a7c1a681a1059e040400d8931025e2662080c383023a247497a89ae81c73b7c40f4099804e00c4023810101c6086c1b080991b2e348c0cc835500ba0ddc36740998c52394c04c8cf2843714f40cd891e83d336b436e8ebf0062011c1aa8e4b2322452469a419b9b5a1b6c37a803106aa46440cc929081c704040138055007200c407f807b00d206cc07183610336365c17e8355033244e436a872922c1066e080802700aa027407f807b007201a407183610366203c3158189806212ec1aa92ce81c7015401c80e2830b00c46a18d908203009c02a8039021635bc0348313030a0494080868f00360684301899b022e18a467941018062011c18a8dad0db61b7437a8ebf214a062408080e300ea4bdc362814d19c9062601883c1093a171c04680bf06aa066a0c2c0550072009c0858d6f00f6038c347801b008e180c0b3c355094d04061aa87f081c7011c6d686db0dba1d3c75f8355214502663aa874d0e3e386404c40bd862a3df2041c101219e0dd47b88d730256482c12680bd0446168c78940278106015404f808b0f3a096c092802717222f7c1b080e3217a199c5eb40e397660d8417e8117061e2fac4d8891d091a019c8cc81e91341009e297838b03d62c6c20a80550f3a0c541c1811d004e128c85e82df0cc6038c0b38489124611b4033877082cf2e3c0b58bbe81c704741c18bb100f22e1c89d84890a16059c287828d0289009e297838b03d610542e482cf01c60d6c013408b8f3a00e428b81cd0115027e1c5879d0a5e0f040d7849d021a402c201830f0342049404f82cf022e24744cc80ed0971040e7228e8921fd038e8948485023a0c347ab4083810601540818125030a2f845c98be7176a48bc08b80ef0a1a0e0c244891f0a16042c92880e309462fba0c2c103024a01540c481850c122e4408b82e917d631141a689d4830b01540c4831517be2e3c20d818483130c545d88bb3170e03bc0c4807913e23b9a0c4c0ef0912042c07184a31041040e02a8039071603fc03481b302062f845f38bb50912062448f80fb05de2f640c5c35b0f2506265da8d6f174a07540a6863721a5040e02a80ff007201a404b841506ea06cc03d838b020606240c5860906c203ec31582fd103e128c6229189069a086c5eb82110e721cfc15642438cba0c3c167806b0c46166c526418b871603fc01c8069012e0dd420a8103062a06120c4c055062a35bc0c286091746205c85e8394830b2f7c3d983830181040e5d88bb307060c547c786db0f122072060c529037207547c88f850db61f0204fc12517222e1c5cb811d0137122c18189ae810f0d3c5c64083893a01541e0810d08b2188473d841521da06cc081838b2316463c1a6808300aa0f0408690ef08b23eb401c8087175e27545ec4087822e44fc20a83c1062a0dfc99f8d9b0db61b743ae916322460f4426e85851d2217242f4849f081e032481680cb0312061403a83ff01da3e3c48f408397262e1c5c685990e7212ec34640558182021c24b8b21069a462410380550a5e020c0f88c9b196a31ec65b82cd0be603bc08b8cbf0dfe134a041c09b0182021c24b8b21069a4624103808300aa41743218d0481370304102808781060154060852f071644f40438adb19720e0c6d6811d0dba1b7c0f58c9b1d7e1c143c58415013632dc244919508da32a433181cf2692160c72290ff197e12ac2ee92511fba027a04dd18b0fce32d480581990d2e38da043c08701060154060852f071607ac0168047227a030c04d851f071e03e40c58dcd217a3784112c3a103324774381418b966a1054023831706fe20ac68480d70112352204dc02d1baa0a5c150834d2419021e041802d0135020e06080550106125c8c48bc90a5e013c1bf820717162ddc98981f11795020e02a8b7700aa062c041835b1791020e0c5808300aa0e2c9068bc9179a2f2c5e98bad077a03e4043418b81060154060838b0a5e0dfc027818b069a366c5e68bcb0cc6406c08e841703c712241e6418b810601541c5920d179a2f2c5e98bad203603e4812880a810f1bfc405408380aa03041c5852f035e021c5c5818b17990156060808300aa078c24b91890a5e0e2c89e822515be043c0f58c8d042e312a112c52f00622c841a6849703e20e2c2f982451b361d3405f81eb08ea0c9c19483a5096a103c722855b039e1a520f1c0c100aa020c24b8b21069a4624103852f03e2030c82e8fd7095e344202ac2250106030429780551942078c0928c81022e090c661835b217a335c2ce8355136d090e018837f06a23ac450784b50326312c64841e38a5e0e2c0f58ae3227a14ec2b280cf01ae043c1e9405580aa08940418031008e0304297838b227a090c1ad81eb03c604946d6811d0db61b743a78ebf06aa311c4db41e380620d540f183550062010c06b9191032e3222121c38300620e2c1218dad023a1b7c382824b141e099c0cc8c9c84cf0e0c018811d141e36b436f878b071614bc6cd8663033231dc64f84892529092e1a68351241a330464e8c7d199203bc9284243806214bc1c5913d03d6090c1aa824b193a2b7c8c8819301ae3232125c52f0716)) (q (ReplayFast.packedGroup 6 0x2fac66b80c516a600b478981eb085a1e0400d849b1ac5081629d8027091a188c84487830f0a1204384820504360d8418782cf0cba052479680c3038a328210dc623020a19ec8284205902e2eca0e5c0270716063688d83a5023a3edc833877b0f0a011c02783bd0e122f74269913a81c7009c097855506ba0e2c0718ccb168e2d145ef802d223613d46c783b3078612d478984c903d637e421687811782126c6ab40e3804e00842aa835d0716446c27a83b3031a0b3c0e58aa51546038c0fcc4c917c1072e08e8dad02ee1b7c668870522cd038e29d865d061e2f945d88bbf0c4a0714071418d807a1184082934120a206cc0c6814117c106360bb818599a2357406280c304f505de6d686df0e0a04741c1848b10161d7c0618c9e82830e0c5f282b7176104be1c59342825305dc86a41038706119405e40d9851642a204fc6e30179023607d8f2c80af3afc0c240559e760d9c2a4404b832607e2013c0270096015c297838b092e0dac02a8779227a2c8401c82071fc207ac89a8167082a1e741028343069a027c02380d90332023408b8ce11a0a1a7469f408d882a081c9088ce1011a351206ccced1af235ec10d8078813f068402a879d040e0d0c5d68bcb17920b3408140578096009c02a808b007e015404581250b3e1e741c583c1021a027c8058403061e04043fb82cf135600bc591404b8096015475680e5004e015c6bf8d0b179e375c7f08b21022e03bc20c81991b9e0d34046c37f07fe000c50740578096009c02b808c8197272c033893a80af015475680e500ae0d0c1c581b900fa1fdc32e830f059e3cb41a085b70ff50236013804b00ae0154756849700f235ec3158087268e3f841a682cd1af1015e02a8ead01ca00e40858d6f00d23f840d9805681070dfc1a98a0e80af015c29481d50106023428980ef0832045c3a5912e811b2e742e28bc881072f040e58d4680af2eb46968a7f1af1012e013804b0b3e015c02a8039010637746bf8d0b123e0e0c20d80ed0a16143417e8bcf0282375c50e80bf0782043476c40838096015c0468082816f0c3c1678508811b06e404687bb06c102361c1877d0b321022041cced1afa0e0c03c84411759012e02a809d00ae012c6ee8bcf1afe375c48f811d09120a446d6404b80ae015404e804b007203fc034809706ea06cc1c580830c1220441b0408380aa027402580391baa17fc5e58383023a011c866852904ea01cc91c814b0ada02da025cb0315fe35f45d68d7b009601e202bc057024a167c02a8039021601a40d98d6f010602345e78d7f1a96375c685819303aa03bc48a82bb122d023606c812f19da35f45d680ef0a52011c3f790ca81070e2c1e0849d093e04a473d90ef08b20c4c7bb841f227a0234165829f0c8203240658023096639b427483e308160424493813d1361015e02a8039021601a40d98d6f00ae37745e78d7f1a960e0c0238193242243541a68303188a379202bc0550072042c0348097082a020c04e8d6f00ae03640c6807b021600e408a811d247235245e682b51dde09ea0c6c0550072042c03481b31ade04be3048d49179a07544038e15225d03666ea85ff1a8e243c869405780aa00e40858069036635bc1c58d7d1a5a2eb46bd8383023a14a40a680471b5a122402b4099869a392a02bc0730dbe074c3c59222804f015401383910ef2015c2978207092e3f841538397069a08141b581eb00721e7420a913502ce0264023803101b2066489c86cf0d9a1bd43a786790d36129c19384b5074a39142ad8067015601d497b84bf19c503660188079031a03ec06c812f0437045c1bf82cd0a16067c062418d99e22f046c281170fc502661c8849706d608141cb834d1fc202641c88397069a0634103825b0342040c16690d1173d040e081830f059e019c4ac8931091a1cc20c6cba117822efc5ea82fd03820dfc02790d481332ebc04c8b9882cf1cf462540998be64c5202bc02700aa015c04c81670c5206640728031008e0d5489c86cd1c3a129c8de86a082cf011c0c68d35097e065c0b3418d897603947f080d9022e3ac4097c10f1a5d03660878cde813301540728057092e3ab41c88d6f0fee01f406c80991fc20a3c53e891f025e00c41aa818d022e0664507837f036e1a020c6c0471a2a0dfc0db819921a904be68e88090309026608f808701310366314803100f2031425d83550f99026608f8079061e19743fc82cf146901f61c8866d00fa0eb2043c65d061e03141678f3880fb3964774837503b9015e02a8ead01b20c4c0d080e500ae2ed45c98be1174a03bc25f81951276042c03383731395015e7f0805700aa3ab407280d90626021c12d809900f9015e02a8ead01ca0364189808704b6015a043c05501ca00e4756810b00d206cc097835f1fc212ec043859901de2612043c08713a904be25d849717622e1c5cc814d01de25ec24680c5268e3f844c2834d031a2eba072c49700721de41c880ff00f610a40f682b300d2433c0728edd1e260ad41e38f2881b33ab41c881431ade096c06c8bb51726247c08b81d5036e09dc0bb839900e1036612d805700fa3f8404cc8110c662ef203ecb8f208e2efc0dc80d90f31015e5d88b8700f214a40df82770976106431587210f46153a013c055004e00c404c838b01160494080803f8a5e0e2c0f5879d007244f458d812f1896) (ReplayFast.packedGroup 6 0x134c3ce87010a16331c37a8bc68267125c18c80c7026612340d58d1706b61a24686835503c20d7a0d5c133060612340ea81ac826700ac24b83890632011c0638df71c120d6c3448f95052a379c2d484ab021e3f0c6b483a5039a161c20540d587121ad421484d9071e11e2015c53b0632011c063843100563aec06a8fe11a2e1ad419885990a46374492e803d06ba0cd488d8133095a4d047cc40d580561c6437a8319008e031c20c80ef022e0354759800d073a0e6c0d5439d998e0cc42aa8dd087370c6402380c70d120cc4109432783422452015c6db063246cc18c804703320cc42cc81d5005504ce6808b25024236ca015c7250db61b3c18c8047018e3a841008e5503fa04cc0d98059005600b403486c70aaa042c6d54319818e0e6c18c90bd17b50c6606381d507360dfc3dc86db0e9e0e74192825b073e2fb429485c5064e0c645d3439f8f3a45fc0718b81069a3f3c5e8439d818e1ee436f878b0e0a013c1bf81d50736128c0f08be9082e122408e817b08da46544d382510cc6096c092864b0d72073c23093410ac617f401e83d687370e6406381e104b62fc424683030142075412881ad039e1e745ca8319170204145d380f9036a25121ccc0c703c20a2407d82fd061e06dc3db418b870e062a1c8c1930ed90e3e213861503d504a60ea81b702510e360dc89d88653076c295832886ef054c7c14373807a0e720c6c591057617343c641218852125c1c4835b07c24a2c14a84790242063219bc3371cb6394a1b3c59313a50d7e0ea8a16865300c4023838500de1b7475f86e10f5a1b6c3a783550b2244e42bd8328815b02b490140bd8a5602f21acc0470e650d0e0238315068314ac34f433789764b6a005c34100160e1419b8341883214941c2869f0ed6001c37e92f6867f06dc4ec4327864e002c19bc00f206109d60ea842921ce40fc08a82750f5601c212ec02d0186415412e432b8b2649fa193c11721b2187a192c1d51c461b743ae804f06fe06dc17e90d52262147467e430d83b60c94843430989c6162c18441659f9e1d343ac8385054e05945c642a78a5616fa0c6c5b3031a0a9a17bc35b1f290bbe1a686f885bf038c59c404186ae01020c6c35b22f6014c1c48dbf07c2125c97d847905ee19c496a902d1dad0106020818d067d0b5665e8b2b199d099e1ad8266859b04746cc42c18712125c1b582c081731f5437087ad01710b2e6768c9b202a35ea160c4110b790aee20b9192856f3bcc5da409f870a14ac04f8fc4854f0d6c8bd80151f2a0f841c38dbf0b620a5496a91831ce6256a150c3851b1e031408e846e852f355c6ca8d30852b41d41a3429189160a52146c4dd008a112a145c4ad1f7909fe4059025203509ce160900084d31b7475f8f3084cf3e548bd93550719096e0638bc484a3031c5f6424ba4260d3c20342459c0616547024223851209dc3fb88e48437018438c9091012900160cc821b000a1c5a10dc1d70b2606640fe87170e4e002476041f9832600bc75f870f1fde34fa0f1c58f25260bf492341bd870604740f18dac831b0eec7a84185837a12f40cb84a91631031e013835d1642031a0a3cfbd2032450a0a0c04f025f0c0c1f640e386ba2c82063c027004215541ae80c701c603a47e0803d223613d482883a5096a06cc09780f901de03ec6408c77190e31e44c89319190504be0a0812f01d2414401e8dad0db61c640a3819d030a34820a3c1b301d231fc64f80ed19564c648d88147100e323a0c2c19d079633c20a0cb7b01d62e3a071c0c7004e00842aa835d0716038c218911b09ea0e941d984b5028206340f7820503f2044c0c2821b19a60674691421b8772030c1ac8c80840b349c0ce8cd683f341440d981ef007a049418181cb03f232046698117263202da0fcc48d007a06740618d2323c24c643138360839740cc844418d96fa2fac5d98b91091a0c0c08b86f31f5105060138021071605020c2c52f039e094487f414186ba0632071c0c7004e00842aa8fc101c62f7c097cd1b033a332a071c0e302ee33440ce8d2081c72f945d88b8f10161f2437f40c7804e00842aa812f018e038c0a080f901f6335c1b0803d08c232840508cd28283332c540836117be363c9a080c30fc9038e06380e9219e009c010855506ba0e2c1c180e301f203ec01e911b09ea41441d283b3096a06cc0a081850396247c56c84c88397011c230934119b6328c64983030bb50616345846116fd05060a08dad0db63bb457c8609018905065b989911705038e06380e9219e009c09780210aaa0d741c5911b09ea0ecc0718141028e1a1c40041478e3633320a0caa503f1038e01380e920a206cc1ae84f5096a0474010855501c636b436d86df1d761c140a082cf028e334407b806a828f122c0a380c3193e14fc6554141804e41440d980210aaa4d040c28dad0dc21ca401385550282206c64f4141804e15543498dad0dba3afc02380c317820162071c1b30281031e013802106ba038c0e5802706ba446c1e183b309ea04bc01085550716081410d8047018e38145a88b530991031e1ae911b07860ecc27a803d0aaa0e2c24682230a5e279c230913d09a20d840218ae3018e2bca111c38b169a2d3c6cb8cd31e260c0c01680c303d6052421687030f02006c8ee421b954e2aa42648be6840b009c27a84b522360e941c5820516a2))) (q (q (ReplayFast.packedGroup 6 0x10c01580c708622e1c090830d175d014e01585250946010c1c280c708621e8c3ab87af0ec21e14029838900e202f42148121227603641848bae81b300ac06392030862010c09086b50a76162c7298d79007a0d7415f83230a7102f65c392031ca633bc3448cec80e3002c0154053809600ac029812519e6106408b880d0ed5014e3c2804b0056031c0298ca101f201c46be835d22360e942228361020a0784050c1db129101c63c28757074e414c2228d3326820d82029c04b0056155401c80ff1afa01a418a8097082a1daa025c02b070a031c22d84170912047405080d9018a128c08180710dc6012c3b58849013e2032025c04b00560e1408e810300e21b8c0508bb50a3e328c2aa80bd1afd012e0158385023a040c03886df0f16105c244846d0cc61c1436d8eed01420364062811501d203ec07c80790f3a073c0299051009504562518489028a0be412c86bc8207076c01540d9823a00ac1c2818c8143031c0f0802b05c20e1408e90970dbe1e2c15d80a100d61c1436d87190dc60764244841708b6040c0a280e901f246c408a876b01b21e746d48c96822b20141d58842820700ac1708385023a425c36f878b057601ac36d871903b2116c08a8103109a163c0fa80d9039e20b208ad341039204944cf81f51351040e015811d212e1b8c20b876b070a1b7c3c582bb0db61c6406c81031b522ea2081c02b05c201ac0e7879d0912105c1c2851f192e1d8c09c8a9481b300ac6d48d668143047401581d90912128c06381e11092105c1c290970dbe1e2c23686db04d6286a04fc2f321420792029c02b013e2dca025cbad0a3e326a015c0c700562edc029802b018e10c4023804b0142030c01680590d9e1b3437a8e1d203e2c4c0218cf70d6a036407a8d8120f204846c540f586ba03d206cc04b018e014c050802d008e030c02c86cf0dea1b3470e901f005633dc21486b5092e0e240f9838f0c36123c23f83e1022a42a46c540a180960e24029802b018e32942aa8d810062028469b8d6f028601e467b80fb06aa4b4470d9138810f047c04340a18056031c2aa810f1b01012e025802b018e147c6cc404b809600ac0638ca5020615546c040538142014c01580c71b022c4c021855506ba329428f819d1b3233dc1c484970d6a03d41c785a107c2362c1a980d8814300ac0638bb680a700ac0638bb70142014c081c02b018e366420b84890a3e06f46d68103194a198c36d86df1dda1c14099807901f6067c6818145018a188417c84a30d7904ce3ce85291b39014e01580c700a641f4652405380720e24050818f0056031c21881971a6e35bc0a1807919ee03ec0998d8b06b60f848bd8f95052a007c0298fc902e206cc0e687f71b3a197c3fa413386aa3ac427f8eaa814300ac0638115022e0d5483d804b194a439c67b404b8056031c166402b86320664050804b00560c640638353026600c4314810f010646447018d6106e21f72099c0a10096155418c80c71bbe122408e8dad23221b7c01787051a9a46546b78daa8143012c2aa802b0632031c1c48497033202840998d0d0852050c21b802f1a9904ce18c802b033200c43de8e3680970c640cc804a81eb00f419a828b2235012e01583190096030c01680470f7a016206cc389092e10a41d7404b809600ac18c80c719aa0e2424b819906a6028464286b50852148c21b847b0d2205ec3cc934119b232c42cc925c81430dfc02381172062000c041404b809600ac18c80c708b6122408e851f01ea128c0508125190a118c28781a703c2269a050c3190a3e031c244811d1b5a1b7c382919519621b7475f845b00564d0464a85611c720e72025c02b0632011c06383030142047428f8dad04fe036437080e919621ca48d88c9503aa06d402540a180560c64063813319aa0e2424b80a119b206640bd8437010610a408b8c8482f700c434889e7197904ce0158319015703e4061802d07420f64381402b8632011c063802b026602ac07a817b19aa03e4061802d044905ee18c802b026602ac07a817b008e031c28f846b04fe336466383d101d203ec1c3835b1962062e1a38015263103d60638e070a3e3372055c17b026600ac06380ab1c0e37dc1af8489031502ae01c817b0056031c18180ab0f3a042c7018069070606cc1cf40ab875205ec099802b018e0c3c07a80ab1c0503d601c8319008e031c6d6827f0dbe03ec07787051a0201ec0d540ab860600e4063836101f6189c07a8d2501fe01ec80580ab12b90ea62aa802b0632011c06383a507523f0c6ef43a9874a00e42aa817b02660c6402380c70706122408e8dad0dbe1c148ca835f060609fc074806903660e7c7e18daa873f0c6402380c70f3a35bc2ed8d6486bf38243ce806a82f70c64023817b026600ac06380a11c0d06ae08e827f257a03a4783413380560c64023813303560d7c0cc8331073a1efc25a85c0873b031c65e851f1bbd0e6e1988dde86bf155418c80c706be430c6ef435f8e8e0c620d5c02b0632011c063817b1be104ce0158319018e42f46f88df30912047428f8dad198e1b7c3ce8705232a36ca015c49723120e24099802b0632031c6f9917f0332038c1a68dd1006241ec89c8cc70d9e1e943ce86ee8267125c063813301aa0f846fb848d03c207542ce8a1a826700ac063813307c237dc6f98d1701ea106407781171b66) (ReplayFast.packedGroup 6 0x1be03684970056014c2c9800303b20e1406380471f061d140cc86e10e520804181828f0f3a01bc1f0868901aa32fc9898d0e80df0e245a18b411ba60d741b9406d8016000c029802b22fe42f41a6835d00da1d1435786b680db000c85e805300562ef45e4879d16f21da49a0816480170e24001805300560e1400587250e461bd43a78e1d1f061f1c036917f217a0d341ae8b8d17921e947e78b7880db0e64029401f836e19fa005c053065600aa001c02b00a60764036800b003e01bc7c186e10e52000c48f82fd0b2646fa001c02b00de3e0c36e875d240600ac0378f830dba1d7406384310e8a276416f81b3000601c4082812120a2373a038c7910d12342a001c06f0056011c1c29031000603f421c406f80560e140638431155601bc038891f010e2f641ad917b024200540228b9300d24c4c3564087817200aa038c2fd036e00ac2c98aab03b20e14063843100e101be0158593155607641c280c7086206cc037891f05fa01c68e79131022e2f640908b9280df07243598ba4803f01b4005804b17ce01b4005802b00a607640258f830dc21ca400f8d230e8a164c4ec81991bba06cc100803d00d20bf4082891e80a300e407f809700d1007e023806d0016014c025802b070a4c4c66985550e8a3772005c02b00a60e340158053001619f425180c7086201bc1c4807117121cb40008b8d170a0d6c1f0917b1f2a007c01d81c9236235bc14a8051095605d48c189f7081901c6015867d018e10c40388a97024201ee3968bbc80e300ac0638431260a4d04090872d0ed101be01580530016163c33e804b070a0d845c89341174606e44cb8733051a0e52036c053009601b40378815009600ac029867d06c2002c4c780711a4e4d046b1407180a600ac7c186e10f0e1b6c75d80910b1a13ec351406f80da00ac02981d90096031c7028245091a0c0c0d68d2317ce3e0c37086df0e521c149a682010366064c6af803b00d203a407f83a10186334a036c0530056125c5909189069a01b40378ef317b101be1a6802b070a031c0238f830dba1b7c75f875d0e0a4c2c037879101de045c81884d300063cbc6fa406f869a125c06a83d107ce0fcc19e843b198901b6590834d092e462407183890056014c0ec867d001615f403780711f062b5437086dd0e523afc036930b104a32d2038cef5179101be218824280db00e401581d9070a042c6b7806903663b8413a8ce880a701ec06c8053018a1234015838500da106407781170016142c5da91af194501b6218805300e2125c06c8389018a12340158385018e07840368b8719ea011c31181db109201bc50f86db01463e3c20a822880db10c40298071092e03640438389018a123401580c70d6a10a406a8105014211fc051806d1d3208dc13681db0aed028e32b81f314d101b6063805300e2125c06a843101b2021c08280a1018a1234036856e814311dc178861080db01c40638053092e03541f0913b08620364043810500f60314246802b070a0fd40aa80b105ae0b4c03681b305e21b6c4c08ebb01f24b5c651407b8862014c038849701b2021c062848d0056031c01c810b1ade01a405080f501aa439c03d83ef056211dc15c82b50ade0fd405140f5970e33d41ac8cde8143031c218805300e2125c06c808703c2042c062848d005603bc05040d980e2125c1c48053018a1234063843106d603643ce8079059e0c3c3138a471f62196c74482e70baa28fc4ad8a4509de13ec52040d981b201c424b8053018a123402180c7086203d403c82cf061e044c31386b50242291c298855309de28fc2ef84f9148103d606c807107120dac24b8043020a0b14081835d09ea03d4197410381b2041401583850206326c5b9834318ed040e02980c500560e1408185052626011c5d6410399da41f45c340d980e2125c029900b02061e740e7905101b1040e062848d00f20b3c18780fb12b10366038849700a60314246802b0bd603e464d8b73021e322205ec0c3012902be3ce836080e3012c0388d7d00a603140158329176501c60258b0d00a60314021802b018e15541ae84f52236328425a85e3074a03e40388d9713ce3efc057804b0aaa07bc5d940af9a66130c650803d161a010c230822f0bce01e4167830f042a361c8d184e3145901c63b7908880a7012c0298071217a361a038c053009601c46be8191005501c6015805300961554650906d1765014e06c81150712014c021802b070a0c5406c811f00e20c54015838500162ed4023834080e300ac1c280c7086202f40578070817b010c6c4812119e902be1aa8525066e12ec21a8433015d014e05e80d902060c5405e8053008600ac1c280c7086204cc5da8d89008e04841a08cf48267040c18a80bd0712010c0158385023f0dac8bf90bd069a2c245d7913b1fae043c64e8d2f0ef21e940b38cef0a461a7a081c0bd020604568bf90bd06ba35e2081c0bd01b300ac177917e817b014c025802b1b2e42f46c380bd1afa279c6998fb5176502f602580531b2e040c85e8d87094600ac06380bd024a33cc08b80d9137e15ac2b48567134e27044de82f523a9040e07d80f906c21e7465040d9809e0c5c01583850d3d02f602590bd1b0e013c01580c703b60784251894901fe092c6504053809600ac1c280530dc602f476d8bb2817b014c371802b001600ac1c28edb00e3)) (q (ReplayFast.packedGroup 6 0x2e4128402797b20096063800b004a36241bb8df2804b3f04041401f821a39ea00ccd9503b201ba00bc1531b29002e005803b009607348059333004e015c8e6849d21da472c036830f0142005c00f809f0032009200fc0a31531006602b864f002e073499980a100da009c01d90ed239a07848e585bd00e201fc00c8b7317662edc062801f170d00660138057039a4ccc03680a10c9e16f403f91cd093a00ec0f0801700e20c3c8e58019012e1ff203fc28308ad00668058447239a0c3c013803b039a07848e58019071247644b387fd0aae1ec4749816d0166052c08e85b517d101c6036830f00f21b04035859d059e285200bc1cd2666015c05091cd00da0c3c013803b21da12748e589e7201603a40238071002e01ac03f809f004a111c04b8019071209fc1b040259d360ff4012407f964e1d1458f40259d361cf4358401780ae0734050803b039a009c02b849d2016473487691cb266601b418780a3013e3a6c00b81a908a1005e999805700760734013849d2016473487691cb00da0c3c051809f1d36193c223801712de41141158413046e098c1c984f1003227ca00bd33300ae00ec0e68027093a402c8e690ed239601b418780a3013e3a6c223864f0b7a01fc00b8235004a39b406680190726104a03fc07f07bd005e0e6933300ae01b401386710076402c8e690ed239601c418781e10246471400b8e9302da052c059811d022e34942da8d26802f015c0e6900b239a1274876803b2396009c999806d061e028c04f864f0b7a111c74d807101d2033c00b83dd0892035420983930aae00640b7818f01b234641528d2881b3011c1678117025103561f9915f12c9033e1d1840f22be15e2051c5f7049a08ec12385a50b5e17c411580cd050e103c22782a280e301b418781e1093a01e40388ad715ce0b140938b0c80e3027c03880a18a6618f42af409f880a053c26281a509da10bc0b8407180da031424e80e91d3601c435880979d3601b424e864f0ba616f42ae855705061dca038c49d09963d64228801923160e241c981a500e217946cc40718b8616446c381db0b9d01b624e864905b2157c4b485d10761015e4f3800300ae01b45d88d7b06aa01c485e877680e3000c4f3806d1af62ec41aa8057004e402c07480c500e2363c03a877680e3000c2f284cf02ed01b64f3800300e22f2c02b81d9004e164c9608bd5217a01d45f2806d17bd01d624b838906d6402c0e6835b07c245ec14a84d9098a40744b8910880e3015c0ec89e700063e0c37086dd0e521d742c981990e8a480c1008dcb060642f46ed4057804e000c5f189e71bb200c40238d9303320d548c891391bf61b3424b8e1d00ae095c78740578006364c66781d520ba1ee48978d1f0cc237b2013c221004d012e0388003018e012c0218d91176a36248e683330616021c48f8d7f0336365a025c0570096247a02bc0c7000647346b7934117c237fc6668d1d0bda067436e80571bad012e063800300962f8419f8dfe8097012c03880752316345203ac071093a0a24063810724aa108c36590f120260e9403a808717b233146f984fd02c63e0a043c2e5070e0d6c6df404b83aa031c0f080cf009501c619c8003018e01c46ff8be11b221bec3c740718666020c5e7834f00e1020e0638353010636746bf84e300623aac835906d022e04744188ead0db1020e1a980831de6378a041c031033210e479780830d9a047457d8e0280e30adc128406f8b2a1b7c3c586e10f5a0e14332848b023a4c447b3406d86061994869848b0dc21ca43d68787040210fc2bf4053813e075450940259d1e05ba005c0250712000c0058af51ab2031c24b8ead083a2cac5d28c931a960c2c6aa802b86a20eba005c003018e00ac6988af11ab62e843a28d470d12002a015c497018e0e24756841d165609840f581e107f200ac69b8ba7192a35043da8ce6805700ac5cc8b9b170a0764025c2fd036e1b9a015c02b1a5a322c69d87b519c100ae1aa87451912417466f4025804a2e940128d5f000635647e081e91a9500960128fc1004a000c06385551ab6323c5d08bc1052e030c023802d1fd100960018025004e356c6988d470e8a2e82012c027005634dc6b08d4d174e36b401886dd1d7e009428a402b80562e8c6a487451a6500ae013849d0056012c02986cb202a48843248e8d1912325c147830f0cca122c5244053824a01b40298745170901b624e8c89173204341e080311ed20402029c1d91b2a1b7c3c5860700a61d145b84053821a1e741e090ed080606cc06d806a809734b4645809d0f3a33840b58d3a805712740158d2d173a36541e586db1a9e1bd432486190d963382015c49d006a00ac2398b9915262e7c6ca82e50db60bb45c2402b823a03cc8548b990db61b8437a87870c322e1436586210c92172c5d4401f891603c2001c053005602e4001400b871200f41ae81f706e5000e025800b003e42f45eb800300a6012c01587451b9a15544f38cc306c6354a00fc00b0056014c2c9800303b2012c00f8f830e8a0664370872904020c0c1478de10f3a00f42308204803f002c001802b00a6076402580c717d6123418181ad03c22e443598ba320164d04074830f003e0d82005c02b00a6164c0ec800b00da01bc0388bdd177a123418181ad171a4d043b440718056014c1c2835b05ee45ec26e80450d55) (ReplayFast.packedGroup 6 0x2bc8e6830f002f116c00580c7059e005c06280790cca18942458a491d1a291a00bc11d0706002c00b80190c6902be6a780191a5902660068fc1012a002c04c898f00322f4a04cc00d1f8200941c180c5052204740d88cec802f0a3c00b4095801a00947e080c71b022f441e58de680e7002c260831521ee0e942a58e5b065900360068025000601cc6bd8537176101ce03980250016163c6ca81d90dc21b743948ebf1caa025404c804723850256039800d023a00941c180031b4a14dc0574073804a031c0018d93016601cc04a40b38006031c6c980251b7603dc17e8be3014704740618f351b59003601283830016031c001800d1b26028c0398dbb05fa07140e8850280e74d0403940a3804a031c00180959a3e009e0ea802680e7031c0018be301861f82006c0a306ba446c1d2811d004a0e0c0578047005a030c6d686db0dba018475f8059001a03dc0cc8078801b030c01680470016149404a800d033201e40ed81bf00e502be001800b17622efc0e28096814700940018099008e00b40618dad033a1b7475f8059015e009401680c3008e36b436e8ebf01460162057d341033233c2051c00317810266012800b00062ec46ca81d90db6009c38c8b8f26823dfc5d0409785fa005a037c00b05fa01ba041d0f10d960e9431081c680ff002c2a684670f31015e18a836880a7117450d402780ee18c2012c053004a009c19980571935009e01280530016031c6448ca50a4a3f0464d83150982009a012c07f00a600946d682fd06061b6c3a7808305fa3f0404b91cd0e8a32a204bc00b131e1d1404c40838016031c6588cdd1f8212748e681110c9a32f49588c9480ff031c5c0805300322e0c7e0802505fa014c0058b7716ea020c317405380062dec001800b018e333c64f8f830db61c644c78c8f004a0bf465591b1268203a463f8a1d001a0a6a012c003004a327c0018025070601fc5bd404b8076472a012c3830016031c01291cd0666012c029863b1949012e0258c9a80a7014c02bc00b0a7a2dca029c097004b3f041c1800b018e009464a8c890b1e014c5b840258146002c0638057194a070c0128b8080af002c26083150a4a015c013cb73023a009a02bc00b0386015a051c3830016031c04c8cbd1936070c0ec858f0a01012e1c1800b018e32f40258ca881333f0464540978076473402b800b018e06cc0e291cb196231e420d862e81071054096407f8016000c0638ccf0b1e014a037c1c500af002c2c7934d08ce1c8a029c04707d9012e0e2811d002d009e0238eb1219632740438c76804b002c0638383023a005c0018ccf1f1a462c66340178016076431c400b801605440128017004e012c1b6836f09c201bc3248057059e0c3c00f87a700a6076403f8d9500321b84035872903820e440388b8280ff014c00581510096005c012836f09c2009c037836d003e1e9c7e08649061e0b3c02b8389070e0d840e0807116fa330c65c835115a901c607b82151296019c5034053801605440258017004a0dbc270802700de0db400f87a71f82192418782cf07260e241c380c700a6377c6f8836117d233541a882c880a7012c1b68017003e3f04012802700de19241c380c700a633745f88de701e637da029c11d0096005c012836f09c2009c0378649061e0b3c02b80c707123a34245805300fd015e0258017004a0dbc270836d00ae0c3c01380c5018e0e240378e8d0aae193c1678083020e01c46de87348107031c0258389004a005c013806f1d1a0dbc270830f059e0314092875100ff26cc4d78685136101c62298401016204fc476813b0fb101be1b686c308a9015e3248f1700ce157a025c0c7004e005c012804b008601bc02b841d058a0b0c038405780ae0d6c1a68025002e009c037804b00fe020c5c3908b175d020e005802f00fe015c1ad834d0096065c7da91911b0d01fe02b834d0096031c0058bb709063662038c41d058a01fc13981ea80df0fe40d74057804e0e5a025c0270096015c1cb80c71562005c012835b17b60994192825a80af1acc005404b8016064c063802702a207540da827b03c206844e789c30276019c4964027893a005e06380270016000c5f18bb10096005c5ef404b804e031c0018be3092e038c8c48bcb25822f52013c0c700ae36b436e8ebf0016011c04c807100de015c6d686df0f161c1408e845b004e012c0128003193e025c0628083091605dc27b8387054203a403c83d10315020e0018082812f000c013804b00ae01bc0388c9f217a020e6bd80f31b0901c60378057023a009c023802500161e742d3807880df015c6d686db0e32009c6d4800a80af009c012800b000601bc02b81d90ec63e0c06186e10e520e4459080af1995015e013806f0096002c0a8800300e22f040d08d7b00ae12fc1aa917b05ee1a0c4f040718006363a037c00b00060d341ad8ad500af3ed46c2404b804a002c001803d0096015c3b18ad5017e030c1a6911b066a178c26185550766332c57082c080af009400180431616363c1ae838906e5012e005815100062f040238dad0dba3afc61e80c30096155464f404b8016054c6d64027801600bc023802500062d245a58d930326009c6ec855506ba36d488d8ccf1f7e030c19780591bf624fc3664027821e002a012c00b0006031c0128d911bfe0ddc5f04025a31600945da8025004e)))) (q (q (q (ReplayFast.packedGroup 6 0x3400b80130016031c7e08a9b0616012a012c013067e003200cc00d0032005c0058013001a163c2928385092200ac01281c3131e49cc8068073069a1e6408381111c3a33e43ea8bbc8057002c0098629239a005c00580c70026003454b830b00f5009600b841d0016031c009800d0b1e0e140158a9117360c2c08891e7173e05045d4400d806e00ac00b841d071207ac2918037004a004c00580c704b604448e6924f0e2a2e9c1d286210386003201bc025002e3ab400980c700063f0416a8b3d1b562f4418591cd008e37446a6831706fe0222012c017083a12447568013018e000c0128fc107120b5459e8bd1061600b421b8dd0804b002c0098629004900ae0298012804b002c00982fd0b32002c0638017155e0c2c5ed804f06fe0fb400940178002031c00b8be9002e004c000800b070a14942c78fc1093a00941b08111239a2e8c5e681c300e500967e0801700022f3400cc01303b21cdc005401780260004005801706c219a4009800b0002011c0638fc10735005e00980010016031c8e680171ac23f0401781931bbe130424d4017a39a044400980010016163c7c1898f0db63aec7e0849d1a9217e420a81868027002c00c80010026005c7e08d7d062a127429283850b1600ac650810d004a43b2015c00100322ecc000801900263f040158d7c8033004c0058037009e005c00c8013092210741c48fc1006e3ab464d85f5175900de02180131d5a031c7e0830b193a35e45d7802b82fe002a00cc34f1eea05743ad40178026000406380431b323f0424e8ead083a0e246c08ca5176e0c2c0158d8a8027031c0018d93002e004c03c80010006363c0058525018e000c0e88019004f06fc76540198006031c00c8d7b193e1a248368d848027000c5d88013008e0414005800323621e82009c00319e2000c0138037176217b436d86dd1d7e1bd40308047039200ec08b800300d235bc64f80e900ee00b412e8eb30296004a01bc0031a61009e0018bb106b2002a00cc0030aaa35ea006c4c125320cb2000c00d00320e0c00580c70006155401380011bb20c5408e80c10002009c006845b018e000c20a841b00a2347a000c0010032011c0058331003200047c186e10e52002c4c781d9004e00342aa853b0006351c6b78494804f0034000801921da06cc4ec800d000200646d686db0e3243b40d985550016031c01b8027100e3532029c629001500de00690150aaa000400c8047001647341988019018e34340b58daa8033000400680850706002c06380030aaa0064876811d03663cac36f878b004e0b2c6c086070a4a031424f80d300f1009e08e80011e561b6c3a78e530015006600685550002011c1c1845b0016031c0018d931af6149418a8dad0db6432c39d8cf1082a0142000c001001a002c0638555003240545db8b87175a149418a90cb231644ea00cc001002f000c5d84001801a155408e8003002e2f2c006801903b2002c2c783830a7643b40d990d7012e00040c78bbb043e2e7200cc0c717a1005e00b80c7000600645f1800b062a003408e8383003e1054060401980160c5400683830a4a163c00c810d21da1274012c3c1036643da00cc00b000618bc20d8b8e802f003422d800b018e000c80a8051082a2f8c3178bca801b002c006801700321cbc01380251f8200dc5d68bbb010e012e14e8bc8806f00340128fc1004e0064005853b006e021c6bc83530c3900960138017001a00643978025018e3f046c08bd100a636aa013c00d003200940638087004e012c5db80f31b15012e0068019002e1cbc0138079010e009401a84a121e20e9400585250106012c6978baf0076472c0d98dad018603dc0ed821b0db5012e025800b001a006400b84a10e5e009c03c852501061b2c31083371731012e0068019001600ec8e581b31b89009e0068019010e005c25086cb0c421cbc00580270b1e015c0f3807f0366012c1ea4057801a005c250801921e20e9400586530b1e1b2c310872f00fe06cc0e291cb007634f2013c00d0032021c013405385fa03dc0514027804a00d400680170942006487883a5004e32b40054027818e426c5ed4019803200347e0800b018e0474013803717162e54155806f170a47345c44037804a00b402380c304d236b2013c019001a3f040128ced0a6e2e1a00cc00d1f8200941c1800b018e00640138bb7175a149402b4027804e009200cc02500ee03ac50e4017801600dc00c800d018e005c2c781d91b2a18bc37087ad0f8612740f08052802f003424e8017018a122c01b8665023a003422d80c7012a1b2c7468937130636f474c92e7149204e44894095818a002c00c8383004a00dc292831506d2047422d80c7024a2e1c49b80f30cde360c30b8b1519dd005e01b800d02220c3c24e8016806f006401b80c50916031c0068025176e011c06180f32052362c075808719ed00de04c8019004a002c0638037059e02541e5859b174e0abc12d40378132006400680250016031c08880af093a43c41d2803701860f2c3ef40af80320034012845b024a02cc24e80ae8167002c0638d6917e234a426081930c1d02be08e80c70796122c5ca80eb1245026600691cd061e009422d811d059e02640628079093a122c07b89af23b2256204cc11d001a4734005827d012b0094063806b01ee028c5f840198132003424e8fc1012a) (ReplayFast.packedGroup 6 0x4610692d2801f004408f8029002206740078001017e05540138d6f03ee05d2013c011001e009c0ce4029802200a4000800f017e4d0403c862b066e0672014c11f0023003c00880290196430c06740cb82360002014c0290022163c00780010a4a047408180c101f618ac17e81c5252600ec76a87990f3e1e8c0598e570e861cac0eb838905360ab40fd8143029608440c78083102605ca014c011000200a408e815301964a4a014d0c30022163c007823702c500460078145002235bc00080290182054c0c08082805335bc8d8803b000210c42b2802901e6058c02680af0712078c04a83e105ee0d6c14a84d509da08942558a871d92256a014cd6f000200a49038176805300040148181897604d2014cd6f007615947578331025a01141c3835b005100460078010828b003c9a08011822a430c081400f800200440c0858f001e07e408184f5096a06e40eb879b1c4d003e0009341236235bc074814526ae3edc3bd877f1c32003c374903b02a6002c0bb414581d200f40a28565016605ec0f180c3017a415c00e83eb03c206e40eb87d0828b00040a281530832163c2b28db50d1212d4093831706fa3e220a2c58f0aca078c1ae8db50d12446c25a8145025a0e9403b800b0f2a1bb20f1c35305f506062b2819d023e4d046b7815502ea0134836818101710046008819d00f2162c00085250aca06fc4c68ed50f3202e43ac920303031a2404b401180020044300811c80230044000411b8332078a008c58f0aca06e40eb860103321c5c15281fd0022034c39190490d120d82065c11b0f31000611a819f0b1e032c02b80030aca091c027835d0aaa36d488d817f074a00b406192c30246110c0568db103564d040978001038a03dc0c08724848f08d4001819f0196015c12393410e9204ba123c2350496091c0bf424b846a06ac0cf858f0196015c6b79283025d091e11a82458006067c0618a7b1ca508de94180ce846b08dc0868111020e08d47e08565004e09140b180cf01e60bf48368613012a099c05742459f8208d411b81112186009e29280bf00f2162c0134237846a3f040658525046e02fc08f858b1d9600ec8e04237846a3f04065858f046e04548e680cf25060a940b18087012908de0658fc1046a08dc11dc1b325a508de034803b022a0d5411b42359f82032c081819d0182473408e81d70e6d07e61a681f8819708ec0a8853b1f820c4c24e81a1097a162c29282450182067491e81c3032a1e8c4f5872b046a032a122c1510a763f0418981a1097a065c3d486b3017e025c121c35506b6278211dc1510342162c29d85650006067c5e087a90386048c969835b009e446c27a86bb0aaa00747cc817f07d20fac25580c311fa141c47c423783f2163c35986bb020508d609e820283f30bec11a8357024e01bc0e184bd03f20b6a11ac2fb046a0d6c03742358a760c4c30641e3838a078a117c2fd1e460172115c049094d08a62ee8656844b16e48c0400f801e481210fc4bb1ca616642b8421ba47e012a0adc1bb02b506060eb85250e32060410d408181020c2a102c37d069e0a9a0fbc3551cc5024e06187110e261bac36a8093000e30f2026c4890c32046402641f38fee253a006c02f0019000600086f083df000433b41e9800214620f3c00106350796000825e83b700048ab41d980022b220eac001159507460008abe8393000456341c78002306a0dec00116d106c60008b6a835b000463241ab8002304a0d4c00118b9069e0008c52834b000461c419f800230d20cec00116b9066e0008aba8323000455e418d8002301a0c5c0011805061e0008ab282ff00045ff417b800230020bbc00117e505d60008bf682e300045fc416f80022ad20b6c00118bd05ae0008c4882cb000460641638002303a0aec001183105560008c0a82a700045ac4145800230420a0c001156d04e60008c088267000460a412f8002310a096c00117f904a60008ac0824f00045b141238002316208fc001183904760008b5e822f0004547411580023082087c001183d040e0008b5a820300045fa40fd8002305a07ac00118d103ce0008bfa81e3000460240db800231b206cc001187503560008c6681a7000462040cf800230fa066c00118ad031e0008c54818300045b040bf800230c205ec00118b502e60008c36816700045b340af80023142056c00118c5028e0008c6a813300046374097800230ca04ac001189902460008c6081130004638408380022d5a03fc001185501ee0008c2880e70004616406f8002308a02bc0011849014e0008c7280a300045b6404f8002313a025c001184d011e0008a8c806f0004562402b80022b3a012c001158500660008ad0802f0004566401385523eea006c5990949002e01680bc80072d94000c0130016005c31480170016004c00180c7001a07440008be317be2a8c292819117aa0bdc09084dd20ca2e3a00bc00d0026000400580c70006005c5f18bcb17be1a243968bd4802f00340098001018e000c00b8dfb1bb2125c1c486890aaa37b4667802d086e10a434c40178026276400981b90015003600b800b001a004c015809109ba0bdc7e080250032076401b80ad1b4500de00b841d00160034009858f0056263c0238fc100320e1408891cd23ce04bc6a7402b802e002c0638fc1004a00640098a9b06161f3a012c0250032)) (q (ReplayFast.packedGroup 6 0x1e7407990d10201027606790d1021d01b61c5836b0a5e115c03281a1040e3f840f5828905fa03ec26d806d0382024c2a189c881270e2c297830f03ba1aa4068914680db04e40db82770a3501961c5852f227a4ccc0b340078052005401580db01e2005c1c4879d0f4a05ac06c815d05fa03b42aa80c71e0203540d88007033201fc0e687f7036e00be13b8a0b014a271a014c015005200bc063855501e100be014845b005e1e74045855503de030401f843100ca43b2017c52f071607ac89e802908b603cc0c3822102ea04040ca81a11b6a0084838818d02ee04942ce8119133900a6014802f071614bc22d806d02fe1f9c0d784e102ee04940b884db01da0102036c79d00da04743ce808b0126116c092838b0a5e0674001867305fa1f9c48e849d0782037c22c4093823a03b40a9406d8f3a0e2c297845b00da073403280e900ea04bc0878079032612741e081a108b2100c25f855901be0b3c4ee407581d20734045838b0a5e03b40d5815502720bf40c9849d0782068422c84bf0ab2037c4ee406d88b6022c092879d071614bc87f90ed033e04bc0d582fd0232037c273406588b6022c092879d039a0194097810f00f205943f3819302320c9a032c38b0f3a022c26d845b024a01940aa819f023209dc3f3891a80cb019c17e838b0f3a022c26d81cd08b604942978041035604e40c9849d0782068422c80df1261010608c8f18805f116c00a80d501e243b43ce809d021a07340b580d9024a057403f81b105fa03b408c8193123a2bac48a4029802a00bc078879d005206c2017c45b0912010401780830f3a14bc1c581eb08b6022c092819d0ce6047417e8153023a136c13b89ad13560cec0ee404181f603bc02081e5011605c2020c52f071607ac89e81cf0f3a4d2487f8e45030e05dc2e485dd09563f72017c031091214bc20b8029039e0d5455c4029802a00a4078816f030e05c40ba852f071606dc26681eb02ee035c13c8100805310c4190845b0052022c01f4029802a03640b581b7099a079c805827900fd00562b2804101260784032802900da032c00a8101005e481c02b402f8202195408887152442012c092813901d6430200ac093002a01942b281e1005e064c0da807480db00a4032802f012601b400a40758342270a036c56503c201b40878171032606d406181d7138609bc480406d8aca07840eb81b705fa28045758f25138624040c980c3020100a6049804100520052032c0930082005403280298f3a01b40eb856503c201d401480a59d1e3d52036c031033241ac0524065a666402c017856503c2005405a80cb00ca044c036830f051e01d62c98a1480cb473406580b5005e00ec2b281e1012601040188015023605fc0cc906b025a42f403a80650141046e018856501860d547eb8037013e164c0cc906b1212048c1c3835b0492457c4e640cb83ae005205ac0150082024c9a0856503c202d479283550b26075c0028909036e030c0b840b58aca07840188593033241ac0eb8a15014b0bf414790bd01a502860c681c7009a0262049c015005e024c3ce851721da000c0a9811d0aca07840eb81b702fa09dc1bc87f713fd024e00a802f012604742b2859303c2075c0db8a02812700bc041811700821594049803b013e47349a0800302a61a9c0598389040a049c1ad83e10529024e02080150342040c0ca84bf0126000c0889221093a09840a980b3024a03ac33989148127040c02080150fa61d5438985468083005402080c113ce1acc0814041802a00bc2b280410f3a145c0f085550426033c0b181b7249209dc05789ff07120dac1424041805e01040d08015033215940f080a1007a075c35981010126030c00e905707d623ca050c1e1042604540da89c2808300bc01d8565002a164c0cc82a513ce084c0e880950a56027c1c3835b217a0a5406683e1060602bc2ec8200802b005408f804113ce02fa020c041033e00bc0ce83551fae05d43ce851702aa106405090bd1272025a050c0c5061e0b3c2c8848d1472177a020c015023e402c01d802f033a066c02190ed02220f248e580a102ea01e403680bf02aa0a14836830f059e0d5413b809706b628ca00ac19d00861594020879d02ea02d404b8387002a02fc01e8357223613d400e915508c2130c052819f02aa0dac02680b8802b02d404b80410196067c8aa81110caa00540cf8151033a066c02185650342065c25f835506b61274225923713c213b47e440cb80821e740ba9207033901060208097016b3ed40ce404180f206ec0a8802f033a01040aa851702ea07a406181a1032e27148d488f080830e1c295819d0336010c1a5909302ea1c74323928f01720dac0208157017d024e08182a500dd019605a817a805f032c0ce802f00ca15947da8097070e046c04980be823705340d985aa81971acc0174093803a0d5c0ef9056805f15940f081cd023e040c0eb81a1005306641b3400986aa0012003c02f097e0d540cb916b15da129c3aa874d0012001c3898e1902bd009e10a80118126056a007c00f02a200440fc81c30a7617ec25a84f503b5002e0198193018642bc0054011801e0544000853b0aca067400880c3034212f43d48197012e009c01e9057003a1a241f583e50172122447b4027817e0c4c121401182ea00442aa80be802305d401c800f033a0044085823b00d1) (ReplayFast.packedGroup 6 0x12741408599018200ec028803f03e20c14291808303724a0201fc0b3024a122c3398033136900ee00381bd1f82030425d8315022e011c012828102a61664622835b07b6049c059837b24f100ce05981250ce60422017c34d004a4b2c0288047022e001c0de920f093a0a04060834f0976049c2c080b3024a19cc245809b13760c3c8e68312805701149814027800e247c07d81ac804b009400781b0804b001c0de401b837214a43e28f96802f08fc2dd80190712038c24b918909e6010c023819102520664018914b20d6076412780168033010c11f823d04660904105820f0392001c0ec812b008e068c2cc8199133a113408c8489028227b407384a306223d0400c85ad0bad005606d8013800e003c0514011837e0694003c007002a14bc1c581eb082a009400981ed035e006c008811d06c204bc067848901f2037200dc015071614bc0f58013085610b40d78025227a447400d90ff0ab641bc03390ce803700847d84011800e03dc00a838b0a5e07ac009842b085a06bc0f68025010a0194008811f033a07a405c819f017e030c91f83a7011d004600a838b0a5e004c0d780070022000c02b802d004d004617e800701ee0054297801303da0044081804b022a086c06184891cfd00460038033042a006c00880c0803705840034013804a00542978007003607c40718013023a04bc90380ce8027001c00a838b004a006c042852f03e2044c805802b01ee08540178153033a000c03b82fd038209dc009402f800e00541c580250036021429781f10226402c0158215006600bc0aa801183260042017c00701ee00541c580250036021429781f1022607ac805802b082a095411886e4805702140818139023e043c06180eb05fa088c79281f28037009400380850056006c80584b51ff600bc08181390096047c08780c305d500be0928085005e03dc10a89190076238c352403b9e4a252c167813709462532017c12500f204740b283610326030c075811905a2094c0fa89268057009400a8007010a1f9c089401b804a00541c5852f03d605647228c4b024a001c033801b0272012c08780eb0081006e00a80250a5e156c6da8e450716037c0f58159000e021400d81b3024a00ac03c811d02ca0d8406780eb00ea04640978301016d00ae10a80f70366019c0388919059e04dc2518950804b00fc01d802f002a073c72284b521fe194429784e126920e2c00380c30056018c012827109560d542c281d31fae015c07a8bb9033e017c181859d0da100960a081350049018e01f802b064200bc00a81cf1c8a14bc270838b05fe07aa01fc015039e43fc3288e45071614bc0f5913d03da49947ee84ab0ffd00ae00a81cf21fe18fc722852f09c20e2c0f5913d00560094027832f1eb600fa015c02b01c60054015803b005e4d2408a80cd091a065c24b80bf034216744f6402b807600540e790ff0c7e14bc270838b03d6001c7ad802b007f00540e78e45269200f482b8800807700540e78e45096a43fc31f86210a5e13849a4838b03d6105489e80070006011c07c8219018200f419784d10fda2002017c015039e391425a90ff0c4214bc2709349071607ac20a913d000e402c01d82211c6a035c0748217005e030410c8002805f030c01482190057058c02680ae805302b40cf80f509ca06aa00ac007002a06c4017803f018e00a4088806c8053005406c81b103320054014807f01b205ac17e81cd000e021401781b70362030c01580630ac6132c0b48e851391018e5728ec704c623c201fc0150052279c03f4029805e00540d8803f01b2064c014403f802a06c400380c302a200ac042816b044e46a48cb80d903260bf447a402f802a0364805807f000e06c4017816b039e00fa017c01501b206c4805807f032600ac1088007005a0042015c007002a06c401680d9011605ac015900b00fe009e0c9802680570054045816b0362001c06180d9010a019c0cc802b00fe08540e0890304de2712015c01503620364033819900c6022c0b582fd036e024c06d83890056472c0ae87f7005d00ae00a809301b6018c033802b013e06c40458007010a0354089809d240e031a04ec01507120dac00b802b028d024e00a81b101b20664003808b02d603dc17e80c304a6057408380d5082e12240a480dd0e06031c75f85111fc9022e00a80d90362022c03f900b033200a2045c1cf002a03640d88007032600a401fd051018e00fc06d807501aa195424e922108b205741d28db080eb03e41d3923f0efe3afc374800a807f073c00a9051018e06c4003803f00db481c06a403f893a0982014c0150362001c06180e900c60414088815d01aa01dc02680db240e031c014845f074a0eda014c0150712005c015834d06e5006e29781cf039a1e9c7fd855a800f00fc003838b0a5e07ac89e801b03e20dac103845702fe00940d5800302ce1e7402b812f033e064c17e82770716081c26d8fe10342024c4eb401b807e001c1c5852f227a00a40bd80ad01661e7404580bb0fce43b41b08133015e402c03a84db003606842b9403f800e00a4218806d02f6022c01f806d005215540bd406d81c6001c297845707160dac590834d00ca01b408180c121a20672036c00707160dac297845700ca2c841a68fe100da047c05f80e1012d01b6003838b06d614bc22b806516420d340cc806d013a))) (q (q (ReplayFast.packedGroup 6 0xe2424b80e3072e0d341ad80950092016c3698705074202fa00ac48d0cea00041c48013092e038c0798007031612ec2cb862314de08a4539400b802a069a000c001003200cc29d80010016006407980f9015e000c05f80c3009a182c0b180cf268204142cc831303b6261200cc019001600ac010817b017a41e40014021804204b4003818b0006452c0ba4021878a00841a68efe8043001c0d483a7188a025c01280908033001c1ad800b00560e2c622800300320d547eb8355006205d40c585990a4100660058001015e03cc05f81a7019a105c243830301f2030c3118f52802b188c066400b800e0004009804f035a004c122817e8003000400a800106ba05ec00980ad0042026407c8007223636d405183a5017212d40dc81ca800300640098037001605fc091838706ae000401080f5091600f43df911b06ca178c001819f0186066401480a9096e06841f283eb11ed002e0028003003200ec0108357000e446c1d2803f00a6062c0d280f9018636c41d080fd0e021c0c05480611d7e002c03d403f8042004c1c5800706ae446c3df85e30cae00fc0d08f9909d20d241a283eb0086047c0cb804080870664020c48913de23dc31180c3031900fe1ab911b074a008405480a115f21e0c3118481007e166c786403f82ea36c40aa403b806e04b41ae802101f2030c0488007223606a41d283b9012d00de00c8013223a00ac01d817f07660f0c01b8f1300420e2c001819f006e0d74024802d018600a40f5842d098e015c0c980590d9e1c340038db5035a12d4889403b8056008488e83a506f60c5c20b803b000e0694062817501f24264844403b882e00841d2837b062e001c6da84b5000600ec0c5818d0b363e2201dc007009202ac02980c31b62182c0e3806b26820614039402b80260014000c00701aa00040d640139f8200ac009801b02ea000c8c58035a29604b200dc0070315004e003802b003610c400180c3006a0d6c043803b005e000400981a501fa186418386f680771274965803b024a02e40aa80c506aa046440c40358006005c00d80350076066c0d280b90502394c79081548077030c00b8f4f0d9e1bd43a78e530146075430c828101f900d6001802f006a10c400081a925860692015c02b0067001c0d3402b801e031c001801b015e03cc0c8849d03a20e2c17181630c32386437f86f71d7e03ac2cf802d018600ac24580cd2596462c1a6821d012900ae71280f280370024775834d000e000c00d8b2b01e600b40d3841d0712124c05f81b9032207ac29a831d1dba020474d83db012a493c7bb8049033208bc067401b883a0e240f580090a6a0c74001802b0a4610741c484930062001c76e801705c6006c74d8621249e00440d280fd123e3cbc3a083be80230d4401884bb1ca64a6c3ab86d71e5e004403c402b8056061c040812c8057001c01581d9010206a2015c035002e020400183551eca025a013c4bd0d921f2a00ec3f70e4900361c484791e7a11f2004c005001a000c0038001035a099c75681a920da062a002c431001a000c003800f003a002482881b3034a0664015807b03ae00148d881e1069a009c27a8f4d125900ae0068007001e1acc0d24009803a003400780070006069c0158039034a01a40d980088057001c006800f034e000c0c585450ea6393c003800f03ee03f41d381d9086203e47db801320f204840d4401d800e0034007801d031600ac2aa81a680570034003800f003a062c0d280030066247c07480ff01fa00ec009803f0d9e00c4007800703324b0c1aa81a90056017201fc00d000e003c0018033123e00740c581a501fe03f438c847080770c5417e84890702497c38087070dfe3bb437a90d90e521d9c6819227252a0a642ba856903fd0076006800f000e000c00e9207034d0076006800306ba446c061802d000e003c0d292c303521a2400e801307ca0fac0f0848903ae241a019c00f000e042c082818b01fa00cc1d283a7223a069a019c007001e00b46e48db10dd6004c36981a5005a001c0fb8f2f034e1a240d4400d805e000c00680e901aa00cc0b5810b020a03c40ae80c300ee07dc063835d22360e9406c904b0332036c22f868906a605b2019c0d9000e02243158599038a087c063855506ba446c0bc80f1074a105c01683fb01b61b3c3448f2f02d9003601780d5000e022400180d903321664006816b0c56071410f80c71b6a0bf425a9256801b03640018007011246c4006807e805f000c017918b02d900be00380891f82031c8a580d8804b2be42cd86230bdd006e24e92cc800706740178003004a001c0de801b00423114060834d09761664019803b023a181495280830f3e0acc7278ee7016500ee0198025003631141a6802101824d0486881028067001c0de80250036166401080c1097600bc001815301de04d40418033021635bc1898984806700bc00180250036311400381bd0b3200cc03e80b28067116c2448032803700bc0018007037a014400d80b30076054c33982e8807700ec0288303000e06f401780030c464d0415e8102807701441818007037a00bc0018623023a0c3c32e81c50119006e0288303000e06f401780030c46166c0128047022e0c7415e810313c6030425d801b02a6039435a80830a46149a00dc02f00060144003801b037900be0128047022e001c0de802f1f82) (ReplayFast.packedGroup 4 0x3e24e80010782043422c8621000643b40d98555001e062405f400f800240547568125093a04342aa800d001e07bc05784250cd5003e000800f005e155424e83c11d5a007c0868f69045a4054092800d00264b2c1ad834d0006001c726801503b60664115806e802b00040018031001e00bc2aa849d07823ab400f810d1ed208b480a812521da1164006801325960d3431081b321de037c00c8015096a4b3a00ac0010192007c89f8017093a0f0408684590c8a3d640a792cb06b643bc01c90ed251213ac00a820902e5006609f80b10fb204ec09e88ec802b1e5c31693388027000408690ef1ed2116401c90ed000e0a7c7b086590bc2029c011801302e61e5c7478e9703063d042c440138006076c0d08199127627ac09e89dc801b000c00080071ade0c4c0ed81a10332266c49d813113d5002600180010aaa013c00381ad2186067a000c0010012004c006804f000605fc00381ad1fc2067c8a68122801b038c00040098006002400d80090002038c0798fe1006a05d2004c015000200241c480c301f2481c24b80e3072e033400381a7017e06642cc800d07e60c7c24c90dd06ea15b48f6400d81c6002424b80bf000e069c3368389072e23ec47582391d1e019c006890507e2071435f86b9058e033a00ac001002a00b406180f9240e)) (q (ReplayFast.packedGroup 3 0xcc00480050006004c003800d034a06641aa8031123e00242518431000246240d48f2f009208ac3668759036e08bc27c8943001e44aa009c003001a00040038d6f034a150403d400d8002155400680bf0b32000c0cc8011019e35bc0138114802300042aa80bf0b3200240e2862b05fa0074101400d800200242518003000a31148c4834d001a025c25d822b032e047c6b780790c5614a4008400d80120014622834d094646240018e4d0019003e072807c801b000410f914b01a635bc03740098012000480a849d0aaa001c0868ead024a003c05180fd0232001c0d280fd000600340cc891f01da0bf448e80a51229) (q (ReplayFast.packedGroup 2 0xb3c52640038012003400181a50b3a0004181848d06aa003c6b790d100f5003e218865d061e0b7448f400d800200e400486230976165c0018e530eaa1d4c2408e4f0aa206cc03480e900a9002e0038005001200042aa81a7019a002c05f8303000600042aa8199057a004408a8d6f019d00160008555001a) (ReplayFast.packedGroup 1 0x2c00380050002000c02980c5001235bc71980728013014c0628599001210c4149865d061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29144 : (runProg 6 (evenMask 217) (s29144,get4 s29144 0) p29144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s29144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4188,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1226 u8 8),Z5420,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2265 108),(R Z7048 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3097 108),Z7841,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4536,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u85 85),(R Z5857 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,Z7183,Z2433,Z2433⟩,Z3270⟩,⟨⟨Z703,Z4952,Z703,Z703⟩,⟨(R u16 Z1622 16),(R Z6454 u88 88),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2652 52),Z7351,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3470⟩,⟨⟨(R u91 Z967 91),Z5176,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1972 37),(R Z6762 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2843,(R Z7650 u88 88),Z2843,Z2843⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1351,Z5571,Z1351,Z1351⟩,⟨(R u101 Z2310 101),(R Z7085 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨Z501,Z4604,Z501,Z501⟩,⟨Z1513,(R Z5996 u68 68),Z1513,Z1513⟩,⟨(R u104 Z2475 104),(R Z7233 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3289⟩,⟨⟨Z766,Z5065,Z766,Z766⟩,⟨Z1712,Z6522,Z1712,Z1712⟩,⟨(R u52 Z2670 52),Z7387,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3525⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z5211,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u121 Z2106 121),(R Z6800 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),(R Z7687 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1385 91),Z5733,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),(R Z7119 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3194⟩,⟨⟨(R u16 Z570 16),Z4672,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1539,(R Z6134 u71 71),Z1539,Z1539⟩,⟨Z2560,Z7259,Z2560,Z2560⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5085,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1791,Z6598,Z1791,Z1791⟩,⟨Z2764,Z7520,Z2764,Z2764⟩,Z3599⟩,⟨⟨Z1106,Z5297,Z1106,Z1106⟩,⟨(R u108 Z2156 108),(R Z6834 u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3866⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4456 u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1421 91),Z5778,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R Z7144 u71 71),Z2389,Z2389⟩,Z3210⟩,⟨⟨(R Z666 u69 69),Z4904,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1570 27),Z6210,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2597 52),Z7310,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3388⟩,⟨⟨Z909,Z5150,Z909,Z909⟩,⟨(R u37 Z1880 37),(R (R Z6738 u68 68) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2804 u102 102),Z7559,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3651⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5376,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2201 108),(R Z6871 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2979 121),Z7762,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4220,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5441,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2269 108),(R Z7054 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),Z7852,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z462,Z4552,Z462,Z462⟩,⟨Z1500,(R Z5870 u120 120),Z1500,Z1500⟩,⟨(R u16 Z2439 16),(R Z7203 u88 88),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3274⟩,⟨⟨Z707,(R Z4975 u120 120),Z707,Z707⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6460 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2656 52),Z7357,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3475⟩,⟨⟨(R u91 Z979 91),Z5181,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6768 u68 68),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2858,(R Z7657 u88 88),Z2858,Z2858⟩,Z3752⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4308,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨(R u101 Z2317 101),(R Z7092 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3175⟩,⟨⟨Z509,Z4620,Z509,Z509⟩,⟨Z1521,(R Z6012 u68 68),Z1521,Z1521⟩,⟨(R u57 Z2493 57),Z7238,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3294⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5070,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R Z1735 u38 38),Z6530,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7397,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3550⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5231 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2138 u44 44),(R Z6805 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),Z7694,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4395,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1390 91),Z5737,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z7126 u71 71),Z2367,Z2367⟩,Z3198⟩,⟨⟨(R u108 Z595 108),Z4688,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1543,(R Z6158 u71 71),Z1543,Z1543⟩,⟨Z2584,Z7264,Z2584,Z2584⟩,Z3339⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5108,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1814,Z6666,Z1814,Z1814⟩,⟨(R Z2774 u38 38),Z7526,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3616⟩,⟨⟨(R u70 Z1138 70),Z5316,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2160,(R Z6839 u68 68),Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z7732,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3875⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4472,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u91 Z1425 91),(R Z5783 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R Z7162 u71 71),Z2401,Z2401⟩,Z3239⟩,⟨⟨Z671,Z4914,Z671,Z671⟩,⟨(R u91 Z1585 91),Z6254,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,Z7319,Z2632,Z2632⟩,Z3415⟩,⟨⟨Z924,Z5155,Z924,Z924⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6745 u68 68) u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2808,Z7566,Z2808,Z2808⟩,Z3666⟩,⟨⟨Z1205,Z5381,Z1205,Z1205⟩,⟨(R u108 Z2252 108),(R Z6876 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7782,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1307,Z5472,Z1307,Z1307⟩,⟨(R u108 Z2274 108),(R Z7059 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z478,(R Z4576 u120 120),Z478,Z478⟩,⟨Z1504,(R Z5974 u68 68),Z1504,Z1504⟩,⟨(R u108 Z2462 108),Z7210,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3278⟩,⟨⟨(R u70 Z717 70),Z5020,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6486 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u52 Z2660 52),Z7364,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3493⟩,⟨⟨(R u52 Z999 52),Z5190,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1998 101),(R Z6774 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2864 52),(R Z7675 u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1377 27),Z5616,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R (R Z7108 u71 71) u88 88),Z2329,Z2329⟩,Z3182⟩,⟨⟨(R u27 Z522 27),(R Z4636 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1528,(R Z6024 u68 68),Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z7246,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3302⟩,⟨⟨(R u16 Z781 16),Z5077,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1759 u102 102),Z6545,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2732 101),(R Z7506 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3566⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5264 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2144 108),(R (R Z6823 u68 68) u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),Z7702,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4416,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1395 27),Z5750,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),(R Z7132 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3202⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨Z1547,(R Z6166 u71 71),Z1547,Z1547⟩,⟨(R Z2588 u116 116),Z7282,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3353⟩,⟨⟨Z883,Z5131,Z883,Z883⟩,⟨Z1822,Z6686,Z1822,Z1822⟩,⟨(R Z2779 u38 38),Z7533,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3635⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5334,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2170,(R Z6846 u68 68),Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z7739,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4500 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),(R Z5847 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,(R Z7170 u71 71),Z2411,Z2411⟩,Z3259⟩,⟨⟨Z677,Z4937,Z677,Z677⟩,⟨(R u91 Z1592 91),Z6380,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),(R Z7337 u88 88),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3433⟩,⟨⟨Z932,Z5162,Z932,Z932⟩,⟨(R u101 Z1898 101),(R Z6750 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2815,(R Z7638 u88 88),Z2815,Z2815⟩,Z3713⟩,⟨⟨Z1212,Z5403,Z1212,Z1212⟩,⟨(R u108 Z2257 108),(R Z6883 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7789,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4272,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1330,Z5550,Z1330,Z1330⟩,⟨(R u37 Z2285 37),(R Z7066 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z485,Z4588,Z485,Z485⟩,⟨Z1509,(R Z5988 u68 68),Z1509,Z1509⟩,⟨(R u108 Z2467 108),(R Z7227 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3282⟩,⟨⟨(R u16 Z728 16),Z5060,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6491 u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2664 52),Z7369,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3519⟩,⟨⟨(R u52 Z1008 52),Z5197,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u57 Z2067 57),(R (R Z6794 u68 68) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2872 52),(R Z7680 u88 88),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z1381 91),(R Z5713 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,(R (R Z7115 u71 71) u88 88),Z2345,Z2345⟩,Z3187⟩,⟨⟨(R u91 Z554 91),Z4656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1535,(R (R Z6122 u71 71) u88 88),Z1535,Z1535⟩,⟨(R u52 Z2552 52),Z7252,(R u52 Z2552 52),(R u52 Z2552 52)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 Z789 16),Z5081,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1765,Z6558,Z1765,Z1765⟩,⟨(R Z2748 u85 85),(R Z7511 u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3574⟩,⟨⟨(R u21 Z1099 21),Z5276,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2150,(R (R Z6828 u68 68) u88 88),Z2150,Z2150⟩,⟨(R u121 Z2942 121),Z7720,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4436,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1399 27),Z5773,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),(R Z7139 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3206⟩,⟨⟨(R Z643 u5 5),(R Z4720 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1554 27),Z6192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z7290,Z2592,Z2592⟩,Z3382⟩,⟨⟨Z901,Z5141,Z901,Z901⟩,⟨(R u108 Z1846 108),(R (R Z6732 u68 68) u71 71),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2797,Z7554,Z2797,Z2797⟩,Z3642⟩,⟨⟨Z1158,Z5357,Z1158,Z1158⟩,⟨(R Z2194 u44 44),(R Z6853 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),Z7757,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4520,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1461 21),Z5851,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2429,Z7177,Z2429,Z2429⟩,Z3266⟩,⟨⟨(R u16 Z684 16),Z4947,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1606,(R Z6450 u88 88),Z1606,Z1606⟩,⟨(R u52 Z2648 52),(R Z7342 u88 88),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3446⟩,⟨⟨Z936,Z5171,Z936,Z936⟩,⟨Z1958,(R Z6755 u68 68),Z1958,Z1958⟩,⟨Z2827,(R Z7643 u88 88),Z2827,Z2827⟩,Z3724⟩,⟨⟨(R Z1222 u8 8),Z5409,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2261 108),(R Z7042 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3052,Z7834,Z3052,Z3052⟩,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4192,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1227 u8 8),(R Z5427 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2266 108),(R Z7050 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3100 u116 116),Z7846,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z455,(R Z4540 u120 120),Z455,Z455⟩,⟨Z1496,(R Z5863 u120 120),Z1496,Z1496⟩,⟨Z2434,Z7185,Z2434,Z2434⟩,Z3271⟩,⟨⟨Z704,Z4953,Z704,Z704⟩,⟨(R u16 Z1626 16),(R Z6455 u88 88),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2653 52),Z7352,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3471⟩,⟨⟨(R u91 Z971 91),Z5177,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),(R Z6763 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),(R Z7651 u88 88),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1352,(R Z5577 u120 120),Z1352,Z1352⟩,⟨(R u101 Z2311 101),(R Z7086 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3172⟩,⟨⟨Z506,(R Z4608 u120 120),Z506,Z506⟩,⟨Z1515,(R Z6006 u68 68),Z1515,Z1515⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z7235 u88 88),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3290⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5066,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1726,Z6524,Z1726,Z1726⟩,⟨Z2700,Z7389,Z2700,Z2700⟩,Z3545⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z5215,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨Z2112,(R Z6801 u68 68),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z7688,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4379,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1387 91),(R Z5734 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),(R Z7122 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3195⟩,⟨⟨(R u16 Z576 16),Z4676,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1540,(R Z6146 u71 71),Z1540,Z1540⟩,⟨Z2573,Z7260,Z2573,Z2573⟩,Z3319⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5086,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1801,Z6600,Z1801,Z1801⟩,⟨Z2766,Z7521,Z2766,Z2766⟩,Z3602⟩,⟨⟨Z1108,Z5313,Z1108,Z1108⟩,⟨(R u108 Z2157 108),(R Z6836 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2948 57),Z7726,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4460,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u91 Z1422 91),(R Z5779 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R Z7158 u71 71),Z2392,Z2392⟩,Z3211⟩,⟨⟨(R Z668 u69 69),Z4908,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1571 27),Z6214,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2600 52),Z7311,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3390⟩,⟨⟨Z914,Z5151,Z914,Z914⟩,⟨(R u37 Z1882 37),(R (R Z6739 u68 68) u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7560,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3661⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5377,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2222,(R Z6872 u68 68),Z2222,Z2222⟩,⟨(R u121 Z2980 121),Z7766,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4224,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5443,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2270 108),(R (R Z7056 u71 71) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨Z1501,(R Z5871 u120 120),Z1501,Z1501⟩,⟨(R u16 Z2445 16),Z7205,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3275⟩,⟨⟨(R u70 Z714 70),Z4980,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1654 u88 88),(R Z6472 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2657 52),Z7359,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3488⟩,⟨⟨(R u91 Z980 91),(R Z5183 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6769 u68 68),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u52 Z2860 52),(R Z7658 u88 88),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3754⟩⟩,⟨⟨⟨Z35,Z4312,Z35,Z35⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨(R u101 Z2320 101),(R Z7093 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨Z510,Z4624,Z510,Z510⟩,⟨Z1524,(R Z6018 u68 68),Z1524,Z1524⟩,⟨(R u121 Z2516 121),Z7242,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3296⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z5072,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1736,Z6532,Z1736,Z1736⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7501 u88 88),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3551⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5247,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2140 u44 44),(R (R Z6818 u68 68) u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2933 121),Z7695,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4404,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1391 91),(R Z5747 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,(R Z7127 u71 71),Z2368,Z2368⟩,Z3199⟩,⟨⟨(R u108 Z607 108),Z4692,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1544,(R Z6160 u71 71),Z1544,Z1544⟩,⟨Z2585,Z7278,Z2585,Z2585⟩,Z3341⟩,⟨⟨Z830,Z5116,Z830,Z830⟩,⟨Z1817,Z6668,Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z7528,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3620⟩,⟨⟨Z1139,Z5321,Z1139,Z1139⟩,⟨Z2161,(R Z6842 u68 68),Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z7735,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4480,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),(R Z5785 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R Z7164 u71 71),Z2404,Z2404⟩,Z3240⟩,⟨⟨(R u16 Z672 16),(R Z4917 u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1586 91),Z6274,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2633,(R Z7332 u88 88),Z2633,Z2633⟩,Z3417⟩,⟨⟨Z927,Z5156,Z927,Z927⟩,⟨(R u101 Z1894 101),(R (R Z6746 u68 68) u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2810,(R Z7633 u88 88),Z2810,Z2810⟩,Z3670⟩,⟨⟨Z1206,Z5397,Z1206,Z1206⟩,⟨(R u108 Z2253 108),(R Z6877 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7784,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4244,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1319,Z5535,Z1319,Z1319⟩,⟨(R u108 Z2275 108),(R Z7062 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z480,Z4580,Z480,Z480⟩,⟨Z1505,(R Z5976 u68 68),Z1505,Z1505⟩,⟨(R u104 Z2463 104),Z7212,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3279⟩,⟨⟨(R Z720 u80 80),Z5041,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2661 52),Z7365,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3495⟩,⟨⟨Z1001,Z5193,Z1001,Z1001⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z6776 u68 68),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u52 Z2866 52),(R Z7676 u88 88),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4328,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1378 91),Z5653,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2332,(R (R Z7109 u71 71) u88 88),Z2332,Z2332⟩,Z3183⟩,⟨⟨(R u27 Z531 27),Z4644,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1529,(R Z6102 u71 71),Z1529,Z1529⟩,⟨Z2537,Z7247,Z2537,Z2537⟩,Z3303⟩,⟨⟨(R u16 Z783 16),Z5078,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1760 u102 102),Z6546,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2734 101),(R Z7507 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3569⟩,⟨⟨Z1095,Z5267,Z1095,Z1095⟩,⟨(R u108 Z2145 108),(R (R Z6824 u68 68) u88 88),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z7703,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1396 27),Z5751,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),(R Z7134 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3203⟩,⟨⟨(R Z639 u5 5),Z4708,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1549,(R Z6168 u71 71),Z1549,Z1549⟩,⟨(R Z2589 u116 116),Z7284,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3355⟩,⟨⟨Z894,Z5136,Z894,Z894⟩,⟨(R u52 Z1828 52),Z6688,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2784,Z7534,Z2784,Z2784⟩,Z3637⟩,⟨⟨Z1148,(R Z5336 u120 120),Z1148,Z1148⟩,⟨Z2181,(R Z6847 u68 68),Z2181,Z2181⟩,⟨(R u57 Z2956 57),Z7740,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3883⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4504,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5848 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R Z7171 u71 71),Z2418,Z2418⟩,Z3260⟩,⟨⟨Z678,Z4938,Z678,Z678⟩,⟨(R u91 Z1596 91),Z6382,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R Z7338 u88 88),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3441⟩,⟨⟨Z933,Z5165,Z933,Z933⟩,⟨(R u101 Z1899 101),(R (R Z6752 u68 68) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2817,(R Z7640 u88 88),Z2817,Z2817⟩,Z3715⟩,⟨⟨Z1214,(R Z5404 u120 120),Z1214,Z1214⟩,⟨(R u108 Z2258 108),(R Z7037 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7794,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1331,(R Z5568 u120 120),Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R Z7067 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z488,Z4592,Z488,Z488⟩,⟨Z1510,(R Z5990 u68 68),Z1510,Z1510⟩,⟨(R u104 Z2469 104),(R Z7228 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3283⟩,⟨⟨(R u16 Z729 16),Z5061,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6492 u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2665 52),Z7383,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3521⟩,⟨⟨(R u52 Z1009 52),Z5202,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2093 121),(R Z6795 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2874,(R Z7681 u88 88),Z2874,Z2874⟩,Z3811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4356 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z1382 91),Z5715,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,(R (R Z7116 u71 71) u88 88),Z2348,Z2348⟩,Z3188⟩,⟨⟨(R u91 Z555 91),(R Z4660 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1536,(R (R Z6124 u71 71) u88 88),Z1536,Z1536⟩,⟨(R u52 Z2553 52),Z7254,(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u16 Z790 16),Z5082,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1773,Z6561,Z1773,Z1773⟩,⟨Z2753,Z7512,Z2753,Z2753⟩,Z3575⟩,⟨⟨(R u21 Z1100 21),Z5292,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2152,(R Z6829 u68 68),Z2152,Z2152⟩,⟨(R u121 Z2943 121),Z7721,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3859⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4444,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1400 27),Z5774,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R Z7140 u71 71),Z2382,Z2382⟩,Z3207⟩,⟨⟨(R Z644 u5 5),Z4724,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1564 27),Z6194,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2593 u116 116),Z7291,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3384⟩,⟨⟨Z904,Z5142,Z904,Z904⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z6734 u68 68) u71 71),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7555,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3644⟩,⟨⟨(R u21 Z1164 21),Z5366,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2197 108),(R Z6854 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),Z7758,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1467 21),Z5852,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2430,Z7178,Z2430,Z2430⟩,Z3267⟩,⟨⟨(R u16 Z687 16),(R Z4948 u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u16 Z1618 16),(R Z6451 u88 88),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2649 52),Z7343,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3447⟩,⟨⟨(R u27 Z941 27),Z5172,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),(R Z6758 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2829,(R Z7646 u88 88),Z2829,Z2829⟩,Z3742⟩,⟨⟨Z1223,(R Z5412 u120 120),Z1223,Z1223⟩,⟨(R u108 Z2262 108),(R Z7043 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3075 u44 44),Z7835,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4199,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5431,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2267 108),(R Z7051 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3105,Z7847,Z3105,Z3105⟩⟩,⟨⟨Z459,Z4544,Z459,Z459⟩,⟨(R Z1498 u85 85),(R Z5865 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,Z7186,Z2435,Z2435⟩,Z3272⟩,⟨⟨(R u70 Z705 70),(R Z4962 u120 120),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1628,(R Z6456 u88 88),Z1628,Z1628⟩,⟨(R u52 Z2654 52),Z7353,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3472⟩,⟨⟨(R u91 Z973 91),(R Z5179 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1974 37),(R Z6765 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2855 u120 120),(R Z7654 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4300 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨(R u101 Z2313 101),(R Z7089 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3173⟩,⟨⟨Z507,Z4612,Z507,Z507⟩,⟨Z1518,(R Z6008 u68 68),Z1518,Z1518⟩,⟨Z2488,(R Z7236 u88 88),Z2488,Z2488⟩,Z3291⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5067,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R Z1733 u38 38),Z6526,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2703 37),Z7390,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z5224,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨Z2117,(R Z6803 u68 68),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7691,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3818⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R u91 Z1388 91),Z5735,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),(R Z7123 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3196⟩,⟨⟨(R u16 Z582 16),(R Z4680 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1541,(R Z6148 u71 71),Z1541,Z1541⟩,⟨Z2574,Z7262,Z2574,Z2574⟩,Z3321⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5088,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1812,Z6654,Z1812,Z1812⟩,⟨Z2768,Z7522,Z2768,Z2768⟩,Z3604⟩,⟨⟨Z1110,Z5314,Z1110,Z1110⟩,⟨(R u108 Z2158 108),(R Z6837 u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2949 57),Z7730,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z4464,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u91 Z1423 91),Z5780,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2395,(R Z7160 u71 71),Z2395,Z2395⟩,Z3219⟩,⟨⟨(R Z669 u69 69),Z4909,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1580 91),(R Z6246 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2601 52),Z7317,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3412⟩,⟨⟨Z920,Z5152,Z920,Z920⟩,⟨(R u37 Z1883 37),(R (R Z6742 u68 68) u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z7564,Z2806,Z2806⟩,Z3663⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5378 u120 120),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u108 Z2250 108),(R Z6873 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),Z7767,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5452,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2271 108),(R Z7057 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z472,Z4568,Z472,Z472⟩,⟨Z1502,(R (R Z5958 u68 68) u71 71),Z1502,Z1502⟩,⟨(R u16 Z2451 16),Z7206,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3276⟩,⟨⟨(R u70 Z715 70),Z5003,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1655 u80 80),(R Z6476 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2658 52),Z7360,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3489⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R Z6770 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2861,(R Z7659 u88 88),Z2861,Z2861⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4315,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1357,Z5603,Z1357,Z1357⟩,⟨(R u101 Z2322 101),(R Z7094 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z511,Z4628,Z511,Z511⟩,⟨Z1526,(R Z6020 u68 68),Z1526,Z1526⟩,⟨(R u121 Z2519 121),Z7243,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3297⟩,⟨⟨(R u16 Z778 16),Z5074,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1737 u38 38),Z6533,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7502 u88 88),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3563⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5251,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2141 u44 44),(R (R Z6819 u68 68) u88 88),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),Z7696,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4407 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1392 91),(R Z5748 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z7128 u71 71),Z2371,Z2371⟩,Z3200⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4696 u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1545,(R Z6162 u71 71),Z1545,Z1545⟩,⟨Z2586,Z7280,Z2586,Z2586⟩,Z3351⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5120,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1818,Z6678,Z1818,Z1818⟩,⟨(R Z2777 u38 38),Z7529,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3632⟩,⟨⟨(R u70 Z1140 70),Z5330,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2162,(R Z6843 u68 68),Z2162,Z2162⟩,⟨(R u57 Z2953 57),Z7736,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4488,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),Z5788,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z7165 u71 71),Z2406,Z2406⟩,Z3245⟩,⟨⟨(R u16 Z674 16),Z4926,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1590 91),(R Z6354 u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2636,(R Z7333 u88 88),Z2636,Z2636⟩,Z3418⟩,⟨⟨Z930,Z5159,Z930,Z930⟩,⟨(R u101 Z1895 101),(R (R Z6747 u68 68) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2811,(R Z7634 u88 88),Z2811,Z2811⟩,Z3707⟩,⟨⟨Z1208,(R Z5399 u120 120),Z1208,Z1208⟩,⟨(R u108 Z2255 108),(R Z6881 u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7785,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1324,(R Z5538 u120 120),Z1324,Z1324⟩,⟨Z2276,(R Z7063 u71 71),Z2276,Z2276⟩,(R u121 Z3142 121)⟩,⟨⟨Z481,Z4584,Z481,Z481⟩,⟨Z1506,(R (R Z5982 u68 68) u88 88),Z1506,Z1506⟩,⟨Z2464,Z7213,Z2464,Z2464⟩,Z3280⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6489 u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2662 52),Z7367,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3496⟩,⟨⟨(R u52 Z1002 52),Z5194,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z6777 u68 68),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2868,(R Z7677 u88 88),Z2868,Z2868⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1379 91),Z5661,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R (R Z7112 u71 71) u88 88),Z2341,Z2341⟩,Z3184⟩,⟨⟨(R u91 Z544 91),Z4648,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1531,(R Z6104 u71 71),Z1531,Z1531⟩,⟨Z2541,Z7248,Z2541,Z2541⟩,Z3306⟩,⟨⟨(R u16 Z784 16),Z5079,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1761 u102 102),Z6550,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2738 101),(R Z7509 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3570⟩,⟨⟨(R u21 Z1096 21),Z5270,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 Z2147 108),(R (R Z6826 u68 68) u88 88),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),Z7704,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4424,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u27 Z1397 27),Z5760,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2379 u102 102),(R Z7135 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3204⟩,⟨⟨(R Z640 u5 5),(R Z4712 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1551,(R Z6186 u88 88),Z1551,Z1551⟩,⟨(R Z2590 u116 116),Z7285,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3357⟩,⟨⟨Z896,Z5138,Z896,Z896⟩,⟨(R u52 Z1834 52),Z6712,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2786,Z7536,Z2786,Z2786⟩,Z3639⟩,⟨⟨(R u21 Z1151 21),Z5346,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2188,(R Z6850 u68 68),Z2188,Z2188⟩,⟨(R u121 Z2973 121),Z7754,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3891⟩⟩,⟨⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1447,(R Z5849 u120 120),Z1447,Z1447⟩,⟨Z2420,Z7174,Z2420,Z2420⟩,Z3264⟩,⟨⟨Z681,Z4941,Z681,Z681⟩,⟨(R u91 Z1597 91),Z6390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),(R Z7340 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3443⟩,⟨⟨Z934,Z5166,Z934,Z934⟩,⟨(R u101 Z1901 101),(R Z6753 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,(R Z7641 u88 88),Z2821,Z2821⟩,Z3716⟩,⟨⟨Z1216,Z5405,Z1216,Z1216⟩,⟨(R u108 Z2259 108),(R Z7039 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7795,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4284,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,Z5569,Z1347,Z1347⟩,⟨(R u101 Z2304 101),(R (R Z7083 u71 71) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z497,Z4596,Z497,Z497⟩,⟨Z1511,(R Z5992 u68 68),Z1511,Z1511⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z7229 u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3284⟩,⟨⟨(R u16 Z733 16),Z5062,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6494,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2666 52),Z7385,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3522⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5204 u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u121 Z2096 121),(R Z6796 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2877 52),(R Z7685 u88 88),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4360,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z1383 91),Z5716,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),(R (R Z7117 u71 71) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3192⟩,⟨⟨(R u91 Z557 91),Z4664,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1537,(R Z6130 u71 71),Z1537,Z1537⟩,⟨(R u52 Z2554 52),Z7255,(R u52 Z2554 52),(R u52 Z2554 52)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u16 Z793 16),Z5083,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1787,Z6562,Z1787,Z1787⟩,⟨Z2760,Z7513,Z2760,Z2760⟩,Z3579⟩,⟨⟨(R u21 Z1102 21),Z5293,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2154 108),(R Z6830 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2945 121),Z7722,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4448,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1403 27),(R Z5775 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2385,(R Z7142 u71 71),Z2385,Z2385⟩,Z3208⟩,⟨⟨Z647,Z4728,Z647,Z647⟩,⟨(R u27 Z1565 27),Z6196,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z7292,Z2594,Z2594⟩,Z3385⟩,⟨⟨Z906,Z5146,Z906,Z906⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z6736 u68 68) u71 71) u88 88),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7556,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3645⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5367,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2198 108),(R Z6855 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),Z7760,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4528,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R Z5853 u120 120),Z1483,Z1483⟩,⟨Z2431,Z7179,Z2431,Z2431⟩,Z3268⟩,⟨⟨Z690,Z4949,Z690,Z690⟩,⟨(R u16 Z1620 16),(R Z6452 u88 88),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2650 52),Z7348,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3449⟩,⟨⟨(R u27 Z945 27),(R Z5174 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R Z6759 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2830,(R Z7647 u88 88),Z2830,Z2830⟩,Z3743⟩,⟨⟨(R Z1224 u8 8),(R Z5414 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2263 108),(R Z7044 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3090 108),Z7836,(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4204,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5432,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2268 108),(R Z7052 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),Z7848,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z460,Z4548,Z460,Z460⟩,⟨(R Z1499 u85 85),(R Z5869 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,Z7187,Z2438,Z2438⟩,Z3273⟩,⟨⟨(R u70 Z706 70),Z4972,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1645,(R Z6458 u88 88),Z1645,Z1645⟩,⟨(R u52 Z2655 52),Z7356,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3473⟩,⟨⟨(R u91 Z977 91),Z5180,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6767 u68 68) u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2856 u120 120),(R Z7655 u88 88),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1354,Z5596,Z1354,Z1354⟩,⟨(R u101 Z2316 101),(R Z7090 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3174⟩,⟨⟨Z508,Z4616,Z508,Z508⟩,⟨Z1519,(R Z6010 u68 68),Z1519,Z1519⟩,⟨(R u57 Z2490 57),(R Z7237 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩,⟨⟨(R Z773 u80 80),(R Z5069 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u38 38),Z6528,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2708 37),Z7391,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3547⟩,⟨⟨(R u21 Z1044 21),Z5228,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2135,(R Z6804 u68 68),Z2135,Z2135⟩,⟨(R u121 Z2931 121),Z7692,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4388,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1389 91),Z5736,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2365,(R Z7125 u71 71),Z2365,Z2365⟩,Z3197⟩,⟨⟨(R Z589 u44 44),Z4684,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1542,(R Z6150 u71 71),Z1542,Z1542⟩,⟨Z2577,Z7263,Z2577,Z2577⟩,Z3326⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5104,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1813,Z6656,Z1813,Z1813⟩,⟨Z2771,Z7525,Z2771,Z2771⟩,Z3613⟩,⟨⟨Z1113,Z5315,Z1113,Z1113⟩,⟨(R u108 Z2159 108),(R Z6838 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2950 57),Z7731,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z4468,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u91 Z1424 91),Z5782,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,(R Z7161 u71 71),Z2398,Z2398⟩,Z3233⟩,⟨⟨(R Z670 u69 69),Z4910,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1584 91),(R Z6248 u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2604 52),Z7318,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3413⟩,⟨⟨Z922,Z5154,Z922,Z922⟩,⟨(R u37 Z1885 37),(R (R Z6743 u68 68) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2807,Z7565,Z2807,Z2807⟩,Z3665⟩,⟨⟨Z1202,Z5379,Z1202,Z1202⟩,⟨(R u108 Z2251 108),(R Z6875 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2982 121),Z7768,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4228,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5462,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),(R Z7058 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z475,Z4572,Z475,Z475⟩,⟨Z1503,(R (R Z5960 u68 68) u71 71),Z1503,Z1503⟩,⟨(R (R Z2456 u40 40) u44 44),Z7209,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3277⟩,⟨⟨Z716,Z5005,Z716,Z716⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6482 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u52 Z2659 52),Z7361,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3491⟩,⟨⟨Z989,(R Z5187 u120 120),Z989,Z989⟩,⟨(R u101 Z1996 101),(R Z6773 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2863,(R Z7673 u88 88),Z2863,Z2863⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨Z2325,(R (R Z7107 u71 71) u88 88),Z2325,Z2325⟩,Z3181⟩,⟨⟨(R u27 Z518 27),Z4632,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1527,(R Z6022 u68 68),Z1527,Z1527⟩,⟨(R u121 Z2525 121),Z7245,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3300⟩,⟨⟨(R u16 Z780 16),Z5076,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,⟨(R u101 Z2729 101),(R Z7503 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3564⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5261,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2143 u44 44),(R (R Z6820 u68 68) u88 88),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2935 121),Z7700,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4408 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1393 91),(R Z5749 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z7131 u71 71),Z2374,Z2374⟩,Z3201⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨Z1546,(R Z6164 u71 71),Z1546,Z1546⟩,⟨Z2587,Z7281,Z2587,Z2587⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z5127,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 Z1821 52),Z6680,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2778 u38 38),Z7530,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3633⟩,⟨⟨(R u70 Z1141 70),Z5333,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2168,(R Z6845 u68 68),Z2168,Z2168⟩,⟨(R u57 Z2954 57),Z7738,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4496,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R Z5839 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R Z7166 u71 71),Z2407,Z2407⟩,Z3258⟩,⟨⟨(R u16 Z675 16),Z4930,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1591 91),Z6362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),(R Z7334 u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3432⟩,⟨⟨Z931,(R Z5161 u120 120),Z931,Z931⟩,⟨(R u101 Z1896 101),(R Z6748 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2813,(R Z7637 u88 88),Z2813,Z2813⟩,Z3708⟩,⟨⟨Z1210,Z5401,Z1210,Z1210⟩,⟨(R u108 Z2256 108),(R Z6882 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7786,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4252,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,Z5544,Z1329,Z1329⟩,⟨(R u37 Z2278 37),(R Z7065 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z482,Z4587,Z482,Z482⟩,⟨Z1507,(R Z5986 u68 68),Z1507,Z1507⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7214,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3281⟩,⟨⟨(R u16 Z726 16),Z5059,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6490 u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2663 52),Z7368,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3517⟩,⟨⟨(R u52 Z1005 52),Z5196,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R Z6778 u68 68),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u52 Z2870 52),(R Z7679 u88 88),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4348,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1380 91),Z5671,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,(R (R Z7113 u71 71) u88 88),Z2342,Z2342⟩,Z3186⟩,⟨⟨(R u91 Z550 91),Z4652,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1533,(R Z6106 u71 71),Z1533,Z1533⟩,⟨(R u52 Z2544 52),Z7251,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3309⟩,⟨⟨(R u16 Z787 16),Z5080,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1763 u102 102),Z6552,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2740 101),(R Z7510 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3572⟩,⟨⟨(R u21 Z1097 21),(R Z5273 u120 120),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2148,(R (R Z6827 u68 68) u88 88),Z2148,Z2148⟩,⟨(R u121 Z2941 121),Z7718,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3841⟩⟩,⟨⟨⟨Z161,Z4428,Z161,Z161⟩,⟨(R u27 Z1398 27),Z5767,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),(R Z7136 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3205⟩,⟨⟨(R Z642 u5 5),(R Z4716 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1552,(R Z6188 u88 88),Z1552,Z1552⟩,⟨(R Z2591 u116 116),Z7286,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3359⟩,⟨⟨Z898,Z5139,Z898,Z898⟩,⟨(R u104 Z1845 104),(R (R Z6731 u68 68) u71 71),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2788,Z7552,Z2788,Z2788⟩,Z3641⟩,⟨⟨(R u21 Z1152 21),Z5352,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2193 u44 44),(R Z6851 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),Z7756,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4516,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1455 21),Z5850,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,(R Z7176 u88 88),Z2427,Z2427⟩,Z3265⟩,⟨⟨(R u16 Z683 16),Z4945,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1598 91),Z6398,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R Z7341 u88 88),Z2646,Z2646⟩,Z3445⟩,⟨⟨Z935,Z5169,Z935,Z935⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6754 u68 68),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2824,(R Z7642 u88 88),Z2824,Z2824⟩,Z3718⟩,⟨⟨Z1219,(R Z5408 u120 120),Z1219,Z1219⟩,⟨(R u108 Z2260 108),(R (R Z7041 u71 71) u88 88),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7796,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4288,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1350,Z5570,Z1350,Z1350⟩,⟨(R u101 Z2307 101),(R Z7084 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨Z499,Z4600,Z499,Z499⟩,⟨Z1512,(R Z5994 u68 68),Z1512,Z1512⟩,⟨(R u108 Z2473 108),(R Z7232 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3288⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6496,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2667 52),Z7386,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3524⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5208,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2102 121),(R Z6797 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),(R Z7686 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1384 91),Z5732,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),(R Z7118 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3193⟩,⟨⟨Z565,Z4668,Z565,Z565⟩,⟨Z1538,(R Z6132 u71 71),Z1538,Z1538⟩,⟨(R u52 Z2557 52),Z7256,(R u52 Z2557 52),(R u52 Z2557 52)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u16 Z796 16),(R Z5084 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1788,Z6564,Z1788,Z1788⟩,⟨Z2762,Z7517,Z2762,Z2762⟩,Z3598⟩,⟨⟨(R u21 Z1104 21),(R Z5294 u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2155 108),(R Z6833 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2946,Z7724,Z2946,Z2946⟩,Z3863⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4452,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1404 27),Z5776,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R Z7143 u71 71),Z2388,Z2388⟩,Z3209⟩,⟨⟨(R Z665 u69 69),Z4732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),Z6198,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2595 52),(R Z7308 u88 88),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3386⟩,⟨⟨Z907,Z5148,Z907,Z907⟩,⟨(R u37 Z1879 37),(R (R Z6737 u68 68) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7558,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3649⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z5369 u120 120),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2200 108),(R Z6869 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2978 121),Z7761,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u85 85),Z5854,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z7182,Z2432,Z2432⟩,Z3269⟩,⟨⟨(R u70 Z702 70),Z4951,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1621,(R Z6453 u88 88),Z1621,Z1621⟩,⟨(R u52 Z2651 52),Z7350,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3469⟩,⟨⟨(R u27 Z954 27),Z5175,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),(R Z6761 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2831,(R Z7649 u88 88),Z2831,Z2831⟩,Z3745⟩,⟨⟨(R Z1225 u8 8),Z5419,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2264 108),(R Z7047 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3094 108),Z7840,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29144 ok29144)
