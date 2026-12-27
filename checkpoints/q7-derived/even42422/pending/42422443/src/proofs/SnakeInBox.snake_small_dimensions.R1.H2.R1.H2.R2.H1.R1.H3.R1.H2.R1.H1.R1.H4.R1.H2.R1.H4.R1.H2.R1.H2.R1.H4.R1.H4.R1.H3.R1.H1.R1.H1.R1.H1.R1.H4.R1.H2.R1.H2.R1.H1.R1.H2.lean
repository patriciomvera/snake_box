import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s31290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1080959575597105180) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (lf 9298240007367613317292)) (node (node (lf 1171471) (lf 107215269134364) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 9297942731852075089960) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364884) (lf 9529851918) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980549861)) (node (node (lf 88520954912905) (lf 878304193998700596) (lf 88520954912905) (lf 88520954912905)) (node (lf 516153) (lf 9372080992216517935150) (lf 516153) (lf 516153)) (node (lf 139103322218709) (lf 15570518042) (lf 139103322218709) (lf 139103322218709)) (lf 14093884496544902529086)) (node (node (lf 87421577519247) (lf 810731499300290584) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 12013797408) (lf 35738221977629) (lf 35738221977629)) (node (lf 1612353544697692198) (lf 1622064) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 954868679756480540) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 8781343810401557757964) (lf 1695949) (lf 1695949)) (lf 9372026984762366017710)) (node (node (lf 10738565256) (lf 963877533244899358) (lf 10738565256) (lf 10738565256)) (node (lf 61026049810471) (lf 9298023796645367906344) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967255) (lf 720657307461222420) (lf 8120967255) (lf 8120967255)) (lf 16712114409)) (node (node (lf 85232590957989897477251082) (lf 954870336271843392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 9298194957620464107604) (lf 2023575) (lf 2023575)) (node (lf 123710025097375) (lf 1044938478380875808) (lf 123710025097375) (lf 123710025097375)) (lf 17114800369)) (node (node (lf 35736342749209) (lf 8265105198911463276568) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 135805524607024) (lf 139100906021037) (lf 139100906021037)) (node (lf 136905372803303) (lf 15570796604) (lf 136905372803303) (lf 136905372803303)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 1135030259721961500) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 846753699786473484) (lf 14832738445) (lf 14832738445)) (lf 111830139851395718072385586)) (node (node (lf 46732801187861) (lf 1080971124227833896) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 8264925065921484406828) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 122055723565076) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 51129237069837) (lf 1135023663659057236) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 13289021576) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 990882084149346340) (lf 15101321437) (lf 15101321437)) (lf 1144052860462170336)) (node (node (lf 15100813465) (lf 774711497837576220) (lf 15100813465) (lf 15100813465)) (node (lf 4228341807) (lf 14899142750) (lf 4228341807) (lf 4228341807)) (node (lf 8255299691) (lf 129757136912476) (lf 8255299691) (lf 8255299691)) (lf 3359035))) (node (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 8412490003615593103390) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 13288701964) (lf 14698602707) (lf 14698602707)) (lf 9224480056518695862450)) (node (node (lf 954862087250813060) (lf 1080971124496269356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661720085) (lf 8855401020266358947884) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 10335109146) (lf 14967070875) (lf 14967070875)) (lf 16980598973)) (node (node (lf 52229017165847) (lf 1135032463510175844) (lf 52229017165847) (lf 52229017165847)) (node (lf 1126004373065261234) (lf 9530433550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693605) (lf 120952453464106) (lf 7315693605) (lf 7315693605)) (lf 3162383)) (node (node (lf 55528894341157) (lf 954857684640038940) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 108861987029018) (lf 1581121) (lf 1581121)) (lf 132507057873125) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 837768490630152220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 178127595274244) (lf 891794099475218444) (lf 178127595274244) (lf 178127595274244)) (lf 69826572574767)) (node (node (lf 9961593105864873598986) (lf 123154631229468) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812884109) (lf 9150395800859894513704) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 990900779202871310) (lf 118211661586583) (lf 118211661586583)) (lf 16443547829)) (node (node (lf 6789122479188201341064) (lf 1026927929504596020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 9298113878533520130106) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520908) (lf 1044957169676173338) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17114816703)) (node (node (lf 122608365592731) (lf 1116976278524887064) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 12013830180) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777095) (lf 15838576688) (lf 131407277777095) (lf 131407277777095)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1008922871206674460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 891800696545083404) (lf 1679499) (lf 1679499)) (lf 9372022478413690945710)) (node (node (lf 5570207763) (lf 1135014319085289502) (lf 5570207763) (lf 5570207763)) (node (lf 131404458745999) (lf 8855392010868080934952) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 8117288049742616723476) (lf 8120885273) (lf 8120885273)) (lf 2056315)) (node (node (lf 981871590588432522) (lf 1035935129564659776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 3825639465) (lf 9298276022413756923988) (lf 3825639465) (lf 3825639465)) (node (lf 140202699514015) (lf 127556637687840) (lf 140202699514015) (lf 140202699514015)) (lf 17114734785)) (node (node (lf 53330676293657) (lf 783713199668314140) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 16577429564) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506789388457) (lf 14765572188) (lf 132506789388457) (lf 132506789388457)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 1117019159478976540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989263) (lf 127552744407052) (lf 6375989263) (lf 6375989263)) (lf 2007251)) (node (node (lf 83418980840614172431630340) (lf 783720902490964012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91882494649641645491191848) (lf 7084360466799689891884) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6241869851) (lf 8707854076080038838292) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 51129505521685) (lf 1026938375871692886) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 1114231) (lf 16711622825) (lf 16711622825)) (node (lf 123709958095008) (lf 1062939679261065252) (lf 123709958095008) (lf 123709958095008)) (lf 1144050660901912768)) (node (node (lf 1335331) (lf 864783491727163420) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 2023656) (lf 8523341855) (lf 8523341855)) (node (lf 16846266603) (lf 130856782774366) (lf 16846266603) (lf 16846266603)) (lf 3244349))) (node (node (node (lf 122891) (lf 954870333587488792) (lf 122891) (lf 122891)) (node (lf 59926403964965) (lf 8855392005370522796062) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 120955675049996) (lf 1744981) (lf 1744981)) (lf 8121131093)) (node (node (lf 10671546515) (lf 1144021519279570988) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 9372080991117006307372) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 999883785980215322) (lf 1810525) (lf 1810525)) (lf 16980549869)) (node (node (lf 34636696870927) (lf 1135033563021803622) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 9932529684) (lf 1548349) (lf 1548349)) (node (lf 130307497681061) (lf 108864268107818) (lf 130307497681061) (lf 130307497681061)) (lf 3326223)) (node (node (lf 95119098552483) (lf 1035922479140667420) (lf 95119098552483) (lf 95119098552483)) (node (lf 35737953509409) (lf 1114154) (lf 35737953509409) (lf 35737953509409)) (lf 132507057823949) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 1135006070465789980) (lf 3154452519) (lf 3154452519)) (node (lf 1035941177349128326) (lf 693631311247785996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110621361578709332567638062)) (node (node (lf 7600842271574514024582) (lf 136352529055772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129754989961356) (lf 7822257249148155150376) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 15570419726) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951)) (node (node (lf 828750302635278472) (lf 1135014320561684532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 8855401042256591503444) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 8117306070738196004896) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824415)) (node (node (lf 8191075032088930599054) (lf 7822194189957278826520) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 1466410) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 127558247759920) (lf 131407143297191) (lf 131407143297191)) (lf 3309861))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 10920724719606218145828) (lf 1135023662652096540) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695883) (lf 8707583855704349605900) (lf 1695883) (lf 1695883)) (lf 1657386792662171696)) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 130854635823246) (lf 9150593959243499175976) (lf 130854635823246) (lf 130854635823246)) (node (lf 991317) (lf 9932505108) (lf 991317) (lf 991317)) (lf 8523833403)) (node (node (lf 18143888236565) (lf 1144021520621748288) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 9372081014206750490710) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 15570567200) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980582593)) (node (node (lf 10625756967207516225560) (lf 954849988058529820) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1135012671898730668) (lf 2023622) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9150666052579048063144) (lf 15973531758) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 1135039055815114780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165199) (lf 9395634188) (lf 13893165199) (lf 13893165199)) (lf 2023635)) (node (node (lf 117110136283283) (lf 878307491996762156) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 8855274919476792344620) (lf 434227) (lf 434227)) (node (lf 6107586587) (lf 6936696432321592819738) (lf 6107586587) (lf 6107586587)) (lf 68726792364093)) (node (node (lf 33537050976269) (lf 1026943873429831776) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 135799081615372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772475619) (lf 120957285662756) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 15235063971) (lf 1080956277062172700) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 15972884590) (lf 17114341567) (lf 17114341567)) (lf 1941613) (lf 3375425))) (node (node (node (lf 1171595) (lf 1116999920173121560) (lf 1171595) (lf 1171595)) (node (lf 33538393350181) (lf 9298239963929923944478) (lf 33538393350181) (lf 33538393350181)) (node (lf 696341) (lf 130851279847436) (lf 696341) (lf 696341)) (lf 8389566517)) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460773) (lf 9150539919346505515054) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 8117414153830718210074) (lf 68725987057693) (lf 68725987057693)) (lf 16980484285)) (node (node (lf 88521357615247) (lf 1144046259834699888) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 990890334245060628) (lf 68723839311931) (lf 68723839311931)) (node (lf 134706081079461) (lf 14764703786) (lf 134706081079461) (lf 134706081079461)) (lf 3277077)) (node (node (lf 125905692565667) (lf 1144008871808172060) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 120959567724636) (lf 106115691421857) (lf 106115691421857)) (lf 139104127590573) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1026922976333217820) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 84671790792716) (lf 876623) (lf 876623)) (lf 132507192058031)) (node (node (lf 10805682313) (lf 783713205909569566) (lf 10805682313) (lf 10805682313)) (node (lf 26941189349391) (lf 9371783751342576058408) (lf 26941189349391) (lf 26941189349391)) (node (lf 712789) (lf 5903651739295679725588) (lf 712789) (lf 712789)) (lf 2023655)) (node (node (lf 50029859676187) (lf 1008913531397734458) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564823) (lf 9150593983432754987092) (lf 1564823) (lf 1564823)) (node (lf 52232641437727) (lf 1062937480237809696) (lf 52232641437727) (lf 52232641437727)) (lf 17114833145)) (node (node (lf 8191210140077751713934) (lf 7896161310237346398232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 417840) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870067985174806694) (lf 990900782289879100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 1144031961552699420) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794187) (lf 90169349013516) (lf 1794187) (lf 1794187)) (lf 16175194345)) (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 9298275998224501112872) (lf 35737416622121) (lf 35737416622121)) (node (lf 794649) (lf 8117414150532183326740) (lf 794649) (lf 794649)) (lf 16980599003)) (node (node (lf 15944730714125) (lf 1026937276360065108) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 9372081023002843512934) (lf 12953526453) (lf 12953526453)) (node (lf 6510338141) (lf 1044957170078826528) (lf 6510338141) (lf 6510338141)) (lf 16712081633)) (node (node (lf 123705863954585) (lf 1080950779503951900) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 14764925020) (lf 4362592315) (lf 4362592315)) (node (lf 1117024664621449384) (lf 130857454583918) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 1144052852273938460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470404365078758055954) (lf 1071933684510490636) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2056371)) (node (node (lf 954846693886673028) (lf 1008900883859898412) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1532083) (lf 8855392013067104190508) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 1044923084815204378) (lf 16846135515) (lf 16846135515)) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 138001528627387) (lf 16577036300) (lf 138001528627387) (lf 138001528627387)) (node (lf 7315693667) (lf 130852890460196) (lf 7315693667) (lf 7315693667)) (lf 3244301)) (node (node (lf 55528894275619) (lf 783720896249823260) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819226783) (lf 108861047504908) (lf 12819226783) (lf 12819226783)) (lf 13429734148749317144620) (lf 3547567))) (node (node (node (lf 1206988890263601156) (lf 107213926793244) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 8264916056523206393896) (lf 59927477755949) (lf 59927477755949)) (node (lf 134155184283858) (lf 84671925010446) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645)) (node (node (lf 2214797333) (lf 1080971124630487086) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 8855464071760653877294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 990900780008177690) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664395965)) (node (node (lf 122606352326807) (lf 1144052856904466556) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 10335739930) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099005867797004452) (lf 15972810794) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195163)) (node (node (lf 125905692598437) (lf 963865983540641820) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559201) (lf 1900680) (lf 12953559201) (lf 12953559201)) (lf 9298240007368016167084) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1116988373152940060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 5682263784414951669772) (lf 1859779) (lf 1859779)) (lf 1957999)) (node (node (lf 9961448981879698046982) (lf 116557561364508) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915460010125) (lf 6862999535715749363752) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283796) (lf 127552878673934) (lf 134155184283796) (lf 134155184283796)) (lf 16980549845)) (node (node (lf 101715631349909) (lf 878307492533633076) (lf 101715631349909) (lf 101715631349909)) (node (lf 516135) (lf 7084387492795500675124) (lf 516135) (lf 516135)) (node (lf 9298167940976811344076) (lf 129752707727386) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14093884496544902398014)) (node (node (lf 122606218076311) (lf 864774695634042904) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 10738393120) (lf 68723839311925) (lf 68723839311925)) (node (lf 1612353545167495206) (lf 14764703792) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 1008911876090232860) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 720652909012058124) (lf 1679555) (lf 1679555)) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 61027123585067) (lf 9371810772940340330536) (lf 61027123585067) (lf 61027123585067)) (node (lf 6510272537) (lf 6936696429023057936404) (lf 6510272537) (lf 6510272537)) (lf 16712114361)) (node (node (lf 85232590957988797898440714) (lf 963877535526600768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 9150666041026793046100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 8707709967489032486944) (lf 140202833862815) (lf 140202833862815)) (lf 17114800353)) (node (node (lf 53330676293663) (lf 9150548914451132366872) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 12616958003) (lf 106115557138605) (lf 106115557138605)) (node (lf 132506789404841) (lf 129754989428796) (lf 132506789404841) (lf 132506789404841)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 1144037459110920220) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 108861046734860) (lf 15906480269) (lf 15906480269)) (lf 2023669)) (node (node (lf 83417800140907063963435012) (lf 1116985074618007563) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 8412499018511429255212) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376104027) (lf 15570468884) (lf 6376104027) (lf 6376104027)) (lf 16846250171)) (node (node (lf 51131384569883) (lf 1135023667417153620) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 16577511560) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212065) (lf 1062939679261016100) (lf 123710025212065) (lf 123710025212065)) (lf 1144052860462170304)) (node (node (lf 123708011454617) (lf 783718697226534940) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 1900595) (lf 4228341791) (lf 4228341791)) (node (lf 7449960491) (lf 130856648556636) (lf 7449960491) (lf 7449960491)) (lf 3391803))) (node (node (node (lf 11342651529) (lf 3539327) (lf 11342651529) (lf 11342651529)) (node (lf 59926672416811) (lf 8855211861385427648542) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 990900779068653580) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 10268893331) (lf 1116987274916986924) (lf 10268893331) (lf 10268893331)) (node (lf 93089501971846011145191444) (lf 8855446056262632734764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569883) (lf 846761396367917082) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 34636831121423) (lf 1144039662764933220) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 16577052686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 122052099309610) (lf 7852564517) (lf 7852564517)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 963864884028997660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356162593) (lf 10335879194) (lf 35738356162593) (lf 35738356162593)) (lf 139104396091627) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 864790088797028380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 81373255860236) (lf 127008023044231) (lf 127008023044231)) (lf 69826438291503)) (node (node (lf 81605370723245044522893318) (lf 123158389325852) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103365704188044) (lf 9297969753449839362088) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 127556637540366) (lf 122609976533143) (lf 122609976533143)) (lf 16443416757)) (node (node (lf 720660063086346376) (lf 1035935128759353396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515687) (lf 9298239979323086733370) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703500) (lf 1062977065743908890) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 17114718431)) (node (node (lf 122606218043535) (lf 7822176175558769311768) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 11006828580) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777063) (lf 15972810800) (lf 131407277777063) (lf 131407277777063)) (lf 3293473))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026937269984591900) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 87970325725196) (lf 1695939) (lf 1695939)) (lf 1974385)) (node (node (lf 5570256915) (lf 1144021518340046878) (lf 5570256915) (lf 5570256915)) (node (lf 104465350049934) (lf 9150539916047970631720) (lf 104465350049934) (lf 104465350049934)) (node (lf 794709) (lf 8781370836397368541204) (lf 794709) (lf 794709)) (lf 8523849851)) (node (node (lf 981886983952621706) (lf 1080971125838446656) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825639449) (lf 9372062998708729348180) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 1062958374448889888) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17114603713)) (node (node (lf 10625612834976808796184) (lf 810734797835190300) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 864795044787683500) (lf 1622067) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 136904835899561) (lf 14899789918) (lf 136904835899561) (lf 136904835899561)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1135033558256893980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731087) (lf 1062926485121482764) (lf 7449731087) (lf 7449731087)) (lf 2007219)) (node (node (lf 83418980840616371454885892) (lf 878300894926897196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124826914795126824) (lf 7084387488397454164012) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376087635) (lf 6051252716781923729434) (lf 6376087635) (lf 6376087635)) (lf 68727732019293)) (node (node (lf 33537319477261) (lf 1117010368419266646) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 2023560) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1071946878650023972) (lf 6913040483) (lf 6913040483)) (lf 1135043461647171776)) (node (node (lf 2885984291) (lf 954855485616750620) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 15839158380) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 15839592556) (lf 16040943843) (lf 16040943843)) (lf 3277117))) (node (node (node (lf 221195) (lf 963877532842246168) (lf 221195) (lf 221195)) (node (lf 33538124898317) (lf 9298113863140357341214) (lf 33538124898317) (lf 33538124898317)) (node (lf 696403) (lf 122055186694156) (lf 696403) (lf 696403)) (lf 8121131061)) (node (node (lf 14429642899) (lf 878300895061114926) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 7822230230848925761582) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 127553683980314) (lf 68725718605853) (lf 68725718605853)) (lf 16980549853)) (node (node (lf 52228882915343) (lf 1144040762276560998) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 12013699092) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081112293) (lf 12616957994) (lf 134706081112293) (lf 134706081112293)) (lf 3178773)) (node (node (lf 99517145063587) (lf 1080958476085461020) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568176) (lf 1114160) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057823917) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 864793387331960860) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 693631311650439180) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110621361574202983892762670)) (node (node (lf 9597722761) (lf 138547794247708) (lf 9597722761) (lf 9597722761)) (node (lf 1062952877763625100) (lf 8264979106917989695528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 129751902421006) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974935)) (node (node (lf 828750302635262088) (lf 1144021519816441908) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466535) (lf 9150548947436481200212) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 10737762336) (lf 53332690001951) (lf 53332690001951)) (lf 140204578824383)) (node (node (lf 8191210140627843104918) (lf 8855211858086892765208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 974890) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266394310) (lf 130857453862960) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 1333096278779019300) (lf 1144030862041055260) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794243) (lf 8781370831999322030092) (lf 1794243) (lf 1794243)) (lf 202317723713584)) (node (node (lf 10403111059) (lf 810740295393411083) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 9298167911833444024360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696345) (lf 990873288056373268) (lf 696345) (lf 696345)) (lf 8255135803)) (node (node (lf 18143888236557) (lf 963886881576763476) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 9298185957018279116896) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 129753110380576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980517089)) (node (node (lf 10625756967207516209176) (lf 963857187447488540) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135011022429913260) (lf 16577790150) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1080992019110461608) (lf 999920076843630684) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 1144046255204073500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 990868890009862156) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 99516071190661) (lf 954857688331354156) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 7896071249239915102252) (lf 483379) (lf 483379)) (node (lf 8255135771) (lf 891800697484607514) (lf 8255135771) (lf 8255135771)) (lf 14020088513050675347548)) (node (node (lf 51129237020685) (lf 1035951072684589152) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 9395658764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 122056797306916) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 15235080355) (lf 1116985074618007580) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 16577839214) (lf 12819325103) (lf 12819325103)) (lf 68726792478821) (lf 3408193))) (node (node (node (lf 1269899) (lf 86870746972188) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820693) (lf 1044956069225005068) (lf 6241820693) (lf 6241820693)) (lf 7852564565)) (node (node (lf 7895918115861830975622) (lf 1008913530592428078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 9298113871936450363438) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718556701) (lf 1044938477978222618) (lf 68725718556701) (lf 68725718556701)) (lf 16980353213)) (node (node (lf 105014166282395) (lf 1135043458626453624) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 135800021188634) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611234) (lf 14898937898) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293461)) (node (node (lf 125906229436579) (lf 837765192095219740) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575613) (lf 15570878600) (lf 12953575613) (lf 12953575613)) (lf 130307497500845) (lf 3277139)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1080966172666970140) (lf 11342766215) (lf 11342766215)) (node (lf 647179) (lf 8117261023746805940236) (lf 647179) (lf 647179)) (lf 140203907735727)) (node (node (lf 9530605704) (lf 878300893987373086) (lf 9530605704) (lf 9530605704)) (node (lf 61026184060971) (lf 7822284270745919422504) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120885333) (lf 6936669407425293664276) (lf 8120885333) (lf 8120885333)) (lf 2023639)) (node (node (lf 50031738724379) (lf 1026927929907249210) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023615) (lf 9298185950421209350228) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 891816091050278944) (lf 69825364418591) (lf 69825364418591)) (lf 17114833137)) (node (node (lf 1318945) (lf 8265096191712208519192) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 1466416) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789404901) (lf 1062958376327938108) (lf 132506789404901) (lf 132506789404901)) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1026943867054456860) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925259) (lf 8117306059743079727116) (lf 1925259) (lf 1925259)) (lf 16175177961)) (node (node (lf 1220629) (lf 963877533915988008) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 9372062974519473537064) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967193) (lf 13288767508) (lf 8120967193) (lf 8120967193)) (lf 16980598971)) (node (node (lf 33537051025429) (lf 1035944475614822484) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 9298276037806919712880) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 1062977066146562080) (lf 53332690051105) (lf 53332690051105)) (lf 16712081601)) (node (node (lf 12953329823) (lf 1116979577059786780) (lf 12953329823) (lf 12953329823)) (node (lf 4362592303) (lf 16577691740) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 1071986466974711916) (lf 1925227) (lf 1925227)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 6641584558137745408030) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 891816089708101644) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 954862087250813074) (lf 1008913530458210348) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466531) (lf 9150539918246993887276) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 8707583863400931000346) (lf 14832853147) (lf 14832853147)) (lf 14020088509751603462204)) (node (node (lf 18144022454287) (lf 1144037463741677664) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 1062947927746248716) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 103358119936042) (lf 59930162520101) (lf 59930162520101)) (lf 3260685)) (node (node (lf 29140078370853) (lf 810742494416699420) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9396355084) (lf 17114325167) (lf 17114325167)) (lf 13429788193594314407980) (lf 3178821))) (node (node (node (lf 1206988891270258698) (lf 107214463729692) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 6641611585233067819048) (lf 59926672416781) (lf 59926672416781)) (node (lf 120960574963860) (lf 87970459942926) (lf 120960574963860) (lf 120960574963860)) (lf 16712114405)) (node (node (lf 88520954929301) (lf 1116999921649516590) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759956) (lf 9298194936729743179822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492372788973043740) (lf 127556637638682) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104127525053)) (node (node (lf 105014166282383) (lf 711652306021744664) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 16577151002) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820260004) (lf 12616958000) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277083)) (node (node (lf 125906229469349) (lf 1008901980485435420) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526433) (lf 15838806124) (lf 12953526433) (lf 12953526433)) (lf 8855504637150434525356) (lf 3244381))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 1135002771930857500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 827477) (lf 5903624713299868942348) (lf 827477) (lf 827477)) (lf 69826572574823)) (node (node (lf 9961593097067773902854) (lf 116561319460892) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304812884133) (lf 7084360464600666636328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 103363622961166) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 8855392020763685584954) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329612) (lf 130852219371546) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 17114816751)) (node (node (lf 105014032031887) (lf 954846689523630104) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 16577200160) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777123) (lf 14898937904) (lf 131407277777123) (lf 131407277777123)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1080969471201902620) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 720652909414711308) (lf 1794253) (lf 1794253)) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 1026927928028200990) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810447) (lf 8265096200508301541416) (lf 61026049810447) (lf 61026049810447)) (node (lf 991319) (lf 891800697081954324) (lf 991319) (lf 991319)) (lf 16712016057)) (node (node (lf 85232590957989897410068490) (lf 1008913531800387648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 9298239993616737894484) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 13288865824) (lf 140202699612375) (lf 140202699612375)) (lf 17114800321)) (node (node (lf 35736342732825) (lf 9150593950447406153752) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 12617932860) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835915945) (lf 130854501072956) (lf 136904835915945) (lf 136904835915945)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 1117018059967332380) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 9395585036) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 83418980732527781374738436) (lf 1116999921246863400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 8855220876281263800364) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869907) (lf 129752305074196) (lf 6241869907) (lf 6241869907)) (lf 16846119099)) (node (node (lf 18143888187405) (lf 1144030866671910996) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 1114163) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 11006246948) (lf 15101321377) (lf 15101321377)) (lf 1144052860462039232)) (node (node (lf 15101075617) (lf 810740295393411100) (lf 15101075617) (lf 15101075617)) (node (lf 8523341883) (lf 1900723) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 15571075166) (lf 16040960235) (lf 16040960235)) (lf 3522875))) (node (node (node (lf 756688309476966532) (lf 83572212072472) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124898341) (lf 8855220868584682405918) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 999907978323410956) (lf 14698569875) (lf 14698569875)) (lf 8389599349)) (node (node (lf 10671562903) (lf 1116999921515298860) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 9298167914032467279916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 10335158298) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 52229017165839) (lf 1080990367493259366) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 1112477078823108628) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 130307766132963) (lf 129749620228138) (lf 130307766132963) (lf 130307766132963)) (lf 3260687)) (node (node (lf 88255274378863047984037892) (lf 1008900880973791260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 10738532384) (lf 35738222010417) (lf 35738222010417)) (lf 139104127639725) (lf 3342661)))) (node (node (node (node (lf 9518673074317735018500) (lf 3424615) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8412526040113757855876) (lf 954862082686615580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442498) (lf 8117234002149041668108) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 110621361578709332567834670)) (node (node (lf 11745353871) (lf 125357412614172) (lf 11745353871) (lf 11745353871)) (node (lf 129754989961380) (lf 9371756729744811786280) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951430) (lf 120955809267726) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991351)) (node (node (lf 828750302635278484) (lf 1080971125033140276) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 9298276008120105762874) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471756) (lf 891802896910549024) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114718399)) (node (node (lf 122608365592719) (lf 6420241640352802766872) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 16577232932) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 127558113525808) (lf 128108608413863) (lf 128108608413863)) (lf 3326241))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 1080980466318344220) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794255) (lf 8117288045344570212364) (lf 1794255) (lf 1794255)) (lf 62129856946225)) (node (node (lf 10134659219) (lf 774711504212951080) (lf 10134659219) (lf 10134659219)) (node (lf 130854635823270) (lf 9298113868637915480104) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967253) (lf 90169885884436) (lf 8120967253) (lf 8120967253)) (lf 8389615723)) (node (node (lf 981886983751221386) (lf 1116999922857476160) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 120957017227296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980582641)) (node (node (lf 10625756950164884652056) (lf 837756396002066460) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697964) (lf 1622195) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136905372803241) (lf 1900742) (lf 136905372803241) (lf 136905372803241)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 1144040757645852700) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14966972615) (lf 846753699786522636) (lf 14966972615) (lf 14966972615)) (lf 2056439)) (node (node (lf 83418980840616371656237060) (lf 837764098019508268) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 7822257251347178405932) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8255168603) (lf 720660605593452570) (lf 8255168603) (lf 8255168603)) (lf 68727732019261)) (node (node (lf 51129505521677) (lf 1135024766928781398) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 1112477078286237708) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 103365099356196) (lf 15504023779) (lf 15504023779)) (lf 3195139)) (node (node (lf 2886000675) (lf 1008898681950502940) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 16577822828) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 15973810286) (lf 16846282987) (lf 16846282987)) (lf 3309885))) (node (node (node (lf 352267) (lf 1008913529116033048) (lf 352267) (lf 352267)) (node (lf 59927477723179) (lf 8855464062964560855070) (lf 59927477723179) (lf 59927477723179)) (node (lf 761941) (lf 15570403340) (lf 761941) (lf 761941)) (lf 8389566565)) (node (node (lf 10671546503) (lf 878304193596047406) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 8265096203806836424750) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 891816090647625754) (lf 68725987057749) (lf 68725987057749)) (lf 16980549821)) (node (node (lf 86441664369572614550765582) (lf 1117024662070427760) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 9933086740) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132901) (lf 1622058) (lf 130307766132901) (lf 130307766132901)) (lf 3195157)) (node (node (lf 125905424130211) (lf 1116987273641295900) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806208975238779568160) (lf 12617580604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104396091565) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 954865381221548060) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 6936669403027247153164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090855)) (node (node (lf 10805698701) (lf 138551552344092) (lf 10805698701) (lf 10805698701)) (node (lf 1433647) (lf 9150422822457658785832) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 130851414065166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2040055)) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 8412724220483030745172) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 10737811488) (lf 69825498701855) (lf 69825498701855)) (lf 140203773386943)) (node (node (lf 8191210140627843104910) (lf 7822203197156533583896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919687724) (lf 2023466) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9076870068535266394278) (lf 1071986461069115440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375401))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 1333096279248805926) (lf 1008923970718318620) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1925315) (lf 738667307521572876) (lf 1925315) (lf 1925315)) (lf 132507192107241)) (node (node (lf 14161207443) (lf 878300894658461736) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 9298194933431208296488) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120868889) (lf 891816090244972564) (lf 8120868889) (lf 8120868889)) (lf 17114833147)) (node (node (lf 33537319477275) (lf 1008922874092453972) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 9298240003512342544486) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 130852622024736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980517057)) (node (node (lf 10805829785) (lf 1008893184392282140) (lf 10805829785) (lf 10805829785)) (node (lf 1135012671898681516) (lf 14764703795) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1117020816129425576) (lf 127558248611934) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267570048622602) (lf 1135043453861691420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972559) (lf 127552744456204) (lf 14966972559) (lf 14966972559)) (lf 2056419)) (node (node (lf 117110136316053) (lf 954870334929666092) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 8265096202707324796972) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 87971265249306) (lf 14967087323) (lf 14967087323)) (lf 14020088513050675347516)) (node (node (lf 51131384569877) (lf 1117015865977405536) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 12013633548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8634112179769926238370) (lf 15570599972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178765)) (node (node (lf 1017911383462019235) (lf 1134999473395925020) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 135805257089116) (lf 12819325087) (lf 12819325087)) (lf 68727060930661) (lf 3440961))) (node (node (node (lf 1155085) (lf 107212987154460) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 6862963506918730334248) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 8781641047976964751372) (lf 121510330785941) (lf 121510330785941)) (lf 7852564533)) (node (node (lf 1253401) (lf 1026927929101942830) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 8855446057362144362542) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861204) (lf 8707709964190497603610) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527069)) (node (node (lf 122606352326811) (lf 1144050657881211000) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 10335182874) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229092) (lf 1900586) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229)) (node (node (lf 99517413531813) (lf 864786790262095900) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575585) (lf 14765064284) (lf 12953575585) (lf 12953575585)) (lf 139104127393965) (lf 3227993)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 1116994970222805020) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1044919785340747788) (lf 876635) (lf 876635)) (lf 140203773452463)) (node (node (lf 10738581644) (lf 878307491057238046) (lf 10738581644) (lf 10738581644)) (node (lf 61027123601455) (lf 8265006128515753967656) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167513) (lf 84672327663636) (lf 5839167513) (lf 5839167513)) (lf 2039929)) (node (node (lf 85231410240267290920763402) (lf 1116999922454822970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 8855473099850629562452) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 103364830920736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114833121)) (node (node (lf 35736342749213) (lf 8855392002071987912728) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472891) (lf 974896) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835916005) (lf 120958896275516) (lf 136904835916005) (lf 136904835916005)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1080987063388209180) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226382986) (lf 8707601870102859120652) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 132507124990184)) (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 9372080988917983051816) (lf 62126769446959) (lf 62126769446959)) (node (lf 991257) (lf 990900779605524500) (lf 991257) (lf 991257)) (lf 17114816747)) (node (node (lf 51129237069845) (lf 1080980471888609364) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 9372081028500401651824) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 90163175047204) (lf 6510338081) (lf 6510338081)) (lf 16711950529)) (node (node (lf 15100813471) (lf 1134993975837704220) (lf 15100813471) (lf 15100813471)) (node (lf 4362592287) (lf 14898937907) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 122060555403356) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131685) (lf 9150341752166807830558) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 103363488743436) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 7822230218758660702340) (lf 1035935128222482476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 9298113870836938735660) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 8781370839695903424538) (lf 14967070931) (lf 14967070931)) (lf 16980599021)) (node (node (lf 52229017165851) (lf 1080989267981631588) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001528610971) (lf 9529876494) (lf 138001528610971) (lf 138001528610971)) (node (lf 6778806309) (lf 13287948330) (lf 6778806309) (lf 6778806309)) (lf 3293453)) (node (node (lf 55528357437477) (lf 837764092583575580) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 9530572814) (lf 17114325151) (lf 17114325151)) (lf 13429788191944845590572) (lf 3195205))) (node (node (node (lf 9887652997285959254020) (lf 102263909990428) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 7822203205952626606120) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 90169483231246) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114389)) (node (node (lf 84122774184073) (lf 1135014320159031342) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 9298239972726016966702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441811996) (lf 120956614574106) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9335178535360133824700)) (node (node (lf 122606352326799) (lf 774702701744455704) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 135800423841824) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611172) (lf 990895278289027120) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293467)) (node (node (lf 99517413499013) (lf 1026916379263352860) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118368) (lf 15973023854) (lf 869299194305118368) (lf 869299194305118368)) (lf 9298240007368015970476) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144009971319816220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 696325) (lf 6936642381429482881036) (lf 696325) (lf 696325)) (lf 62129856897071)) (node (node (lf 9961593105863866925062) (lf 117660831105052) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 8264952085320225423400) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 13288718350) (lf 122609976631495) (lf 122609976631495)) (lf 16443547861)) (node (node (lf 101715631349897) (lf 1008913530995081268) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 9150539925943575281722) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 1044956070164529178) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114816735)) (node (node (lf 122606218076303) (lf 1080947480969052184) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 11006271524) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 1900592) (lf 128108608643271) (lf 128108608643271)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1135012667535654940) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 6936696424625011425292) (lf 1925325) (lf 1925325)) (lf 9372026984762097385646)) (node (node (lf 1812111379) (lf 1116999920575774750) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 8486457129393218813992) (lf 131403384938639) (lf 131403384938639)) (node (lf 712729) (lf 87970862596116) (lf 712729) (lf 712729)) (lf 1121531563521933496)) (node (node (lf 837756402512576650) (lf 1026927930309902400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543157) (lf 9372026969911710318676) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 990900780410830880) (lf 140202699579551) (lf 140202699579551)) (lf 17114734817)) (node (node (lf 53330676293661) (lf 774706000279355420) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 12617441340) (lf 139101174472877) (lf 139101174472877)) (node (lf 136905372803301) (lf 1044956072446230588) (lf 136905372803301) (lf 136905372803301)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468516) (lf 1135032458745249820) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449862223) (lf 990868890009813004) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 83418980840616371656237074) (lf 1135014319756378152) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11215908654132681343016) (lf 6862999537914772619308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255152219) (lf 130851816718356) (lf 8255152219) (lf 8255152219)) (lf 9372081034554964132026)) (node (node (lf 33537319477269) (lf 1008923977362178134) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 1466504) (lf 12416524441) (lf 12416524441)) (node (lf 15101304993) (lf 990882084149395492) (lf 15101304993) (lf 15101304993)) (lf 1144052859925168320)) (node (node (lf 1008911880453079192) (lf 837761893560287260) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 1900663) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 129757271130206) (lf 15906726115) (lf 15906726115)) (lf 3178813))) (node (node (node (lf 106507) (lf 878300893584719896) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 9297942726354516951070) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 1062958373106712588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131109)) (node (node (lf 14429659287) (lf 1135014320024813612) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 9298239971626505338924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 990876586591256602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 52228882915351) (lf 1117019164512288870) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126004372998078618) (lf 135799618535444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108474425509) (lf 130849266073642) (lf 128108474425509) (lf 128108474425509)) (lf 3293455)) (node (node (lf 88255274414894044026257412) (lf 1026915279751708700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 11006967844) (lf 35738221944865) (lf 35738221944865)) (lf 139104396091621) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1116991671687872540) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 5903651734897633214476) (lf 963883583311200390) (lf 963883583311200390)) (lf 110620845065368920025317422)) (node (node (lf 13892837519) (lf 136348770959388) (lf 13892837519) (lf 13892837519)) (node (lf 129753983254668) (lf 7084387486198430908456) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 122055320911886) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040503)) (node (node (lf 828746454143238280) (lf 1116999922052169780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023609) (lf 8265105231896812109908) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 90170691190816) (lf 1826911) (lf 1826911)) (lf 17114587327)) (node (node (lf 7010483411371519295630) (lf 6641602569237720039448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 417834) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 1071977664975962160) (lf 131407143526599) (lf 131407143526599)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 1117009263874179100) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 1044923083875680268) (lf 1925327) (lf 1925327)) (lf 202317723713644)) (node (node (lf 10403094675) (lf 783718703467708456) (lf 10403094675) (lf 10403094675)) (node (lf 130853629116558) (lf 9371900844932887904296) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510256153) (lf 9932455956) (lf 6510256153) (lf 6510256153)) (lf 8389615675)) (node (node (lf 8043618172539877081226) (lf 1135014321366990912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 9150593984532266614870) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 122056528871456) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980582625)) (node (node (lf 10625756967207516225564) (lf 864777994168942620) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1135012671898730676) (lf 1622135) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1117024664621465828) (lf 15839314028) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 1117024657037197340) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 108861046784012) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661736) (lf 8412553061706957799468) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376087579) (lf 720660605996105754) (lf 6376087579) (lf 6376087579)) (lf 68727329366109)) (node (node (lf 51131384602653) (lf 1144031966183538774) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064422427) (lf 98415686270988) (lf 33539064422427) (lf 33539064422427)) (node (lf 15369789603) (lf 13288898596) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 11208532131) (lf 1035920280117379100) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 15973376110) (lf 12953575583) (lf 12953575583)) (node (lf 1126030764565946594) (lf 130857722298476) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3350935))) (node (node (node (lf 1155211) (lf 1026927927625547800) (lf 1155211) (lf 1155211)) (node (lf 59926403964941) (lf 9298194927933650157598) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820693) (lf 129751768203276) (lf 6241820693) (lf 6241820693)) (lf 8389566549)) (node (node (lf 14429708439) (lf 878307492130979886) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 8855392014166615818286) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555767837) (lf 103364428267546) (lf 53332555767837) (lf 53332555767837)) (lf 16980484317)) (node (node (lf 88521357615255) (lf 1135039060579942512) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 16577101844) (lf 35738222026781) (lf 35738222026781)) (node (lf 134705812644005) (lf 129755660517418) (lf 134705812644005) (lf 134705812644005)) (lf 3227925)) (node (node (lf 99517413499043) (lf 1135001672419213340) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238511067168) (lf 1622152) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 139104127590605) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1008908577555300380) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 891797398010150924) (lf 745551) (lf 745551)) (lf 140203907735783)) (node (node (lf 10805698697) (lf 139647305891868) (lf 10805698697) (lf 10805698697)) (node (lf 34637904994347) (lf 9297996775047603634216) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510272597) (lf 1044957168870866958) (lf 6510272597) (lf 6510272597)) (lf 2089207)) (node (node (lf 32437673631771) (lf 954870335869190202) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 8855446078252865290324) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 990879885126139936) (lf 69825364451359) (lf 69825364451359)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843072142) (lf 7822284261949826400280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 129754385449002) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076843046387410583718) (lf 13289095228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424553))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 1080981565829988380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 738667307924226060) (lf 1925339) (lf 1925339)) (lf 16175194349)) (node (node (lf 14161240211) (lf 878307491728326696) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 9298239969427482083368) (lf 62125695688749) (lf 62125695688749)) (node (lf 991329) (lf 103364025614356) (lf 991329) (lf 991329)) (lf 16980599019)) (node (node (lf 51129505521691) (lf 1008922877850550356) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 9298276032309361573990) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 1044956070567182368) (lf 1843297) (lf 1843297)) (lf 16980385985)) (node (node (lf 106113677910169) (lf 1026907583170199580) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 14765416540) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465768) (lf 129757942956140) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1144050653250650140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714383) (lf 1062926485121531916) (lf 16040714383) (lf 16040714383)) (lf 2056403)) (node (node (lf 810731505810817156) (lf 963877534184423468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 8486457131592242069548) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 8117288053041151606810) (lf 14832853203) (lf 14832853203)) (lf 14020088513050675216444)) (node (node (lf 51131384569869) (lf 1135030260728823904) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 9396215820) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3195149)) (node (node (lf 1351717) (lf 1144006672784883740) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 135805257105502) (lf 17114325179) (lf 17114325179)) (lf 68727060930605) (lf 3522881))) (node (node (node (lf 1206980094170578948) (lf 107213658325020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 7822194198753371848744) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206549) (lf 81373390077966) (lf 134705007206549) (lf 134705007206549)) (lf 7852433461)) (node (node (lf 1677910037) (lf 1080959577409585198) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839366271999406669852) (lf 13288816666) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527037)) (node (node (lf 88521357582479) (lf 1144052853146370172) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 12013748250) (lf 68723570860085) (lf 68723570860085)) (node (lf 1062977070778040484) (lf 15838576682) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162395)) (node (node (lf 95119098552453) (lf 954858784151683100) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559225) (lf 14899282014) (lf 12953559225) (lf 12953559225)) (lf 9298240007368016167116) (lf 3178845)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1135009369000722460) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972554) (lf 8707556834106585333772) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 9372026984762366017742)) (node (node (lf 10738581640) (lf 954870333990141982) (lf 10738581640) (lf 10738581640)) (node (lf 61026184060943) (lf 9150449844055423057960) (lf 61026184060943) (lf 61026184060943)) (node (lf 794711) (lf 8117261028144852451348) (lf 794711) (lf 794711)) (lf 1693419988264583224)) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 9150621005030519259220) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 8117414157129253093408) (lf 123710025162911) (lf 123710025162911)) (lf 17114833089)) (node (node (lf 53328528793629) (lf 9150539907251877609496) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 2023472) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608659625) (lf 122058407919676) (lf 128108608659625) (lf 128108608659625)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 1117015860944044060) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 76969035513868) (lf 15906611405) (lf 15906611405)) (lf 1007733)) (node (node (lf 46731190542357) (lf 1080956278874701864) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 7822203208151649861676) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449786155032) (lf 120956211920916) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 17114816731)) (node (node (lf 33537051025421) (lf 1117009268907638868) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 9372081032898448162936) (lf 16711622837) (lf 16711622837)) (node (lf 6510321697) (lf 11006197796) (lf 6510321697) (lf 6510321697)) (lf 16175079617)) (node (node (lf 12953329817) (lf 1144001175226662940) (lf 12953329817) (lf 12953329817)) (node (lf 8523358271) (lf 14899634270) (lf 8523358271) (lf 8523358271)) (node (lf 7315742763) (lf 15571058780) (lf 7315742763) (lf 7315742763)) (lf 3473719))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350187) (lf 7084324430306089467934) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916691) (lf 8117414146134136815628) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 954862087049461892) (lf 1080958477897957420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482805) (lf 9371900847131911159852) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 90170288537626) (lf 16846151899) (lf 16846151899)) (lf 16980599005)) (node (node (lf 18144022421519) (lf 1117018065000661092) (lf 18144022421519) (lf 18144022421519)) (node (lf 855787295844221082) (lf 12013649934) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852630117) (lf 393258) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 55528894308389) (lf 864785690750451740) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 9933226004) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13429788193594314358828) (lf 3227973))) (node (node (node (lf 918828891447050372) (lf 107214866432028) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403915789) (lf 9150368779262130241576) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154714497172) (lf 9529802766) (lf 134154714497172) (lf 134154714497172)) (lf 16712114357)) (node (node (lf 88520954929289) (lf 1144021519413788718) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 9298276001523035996206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890978005) (lf 122056126218266) (lf 123709890978005) (lf 123709890978005)) (lf 2089087)) (node (node (lf 122608365609119) (lf 783709901133414424) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 10737836064) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 999902477677985840) (lf 1892455) (lf 1892455)) (lf 3326235)) (node (node (lf 125906229502117) (lf 1035923578652311580) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 891790800940285964) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p31290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7442487c69813106c20c8eac97c338244094bd98836105c73641b18362206e04b8bee8f970a541f082cc872b14f40d741b19a36365c5f0807108323af440d8ced07ce3ad40a58147029e31946338c0918c6176c0578e2309b6205440c8159025a212c411834d0f0a1f2c1ca82df036200ec5ec41b181ae03d429e81b099db34ac6148cb580623a6a5f0cd9717c232d40c38cd39a4a04d467b4cb597c201c46928135028e053c67b8cbb1d4236a25f0cd97196a33b40ac818717c235bc20c8ebf0836105c40988490eee334c0904ced9ade34941f38445083233b475f8071102a206442588230f561f2c1668397052a0d34048801919ee13840974d1b81262fba676c4191d7e206441187cb072e334e1a78d6c996b01c46cd8ca51a36316c0998145029a33b465a8d99030e3a82652c071194a061c75a8cd3027e30a2652cca518523ad40a384e11c2e3022652c14b02ae04fc0a88d2719a63a846524d9b8836106440d8d9b18b609ec6f2481b98c23af420d841900f61d74404881b1d7f176c6d74ebd84f209dc6334ebb8f9e1d7a74fc41b1d3d3ae631c87050c491e26411878897c3024c5f04eb78f560b3275ac14b026a305a759c84b0ff13ac6406884310bd3abe34d84909d5b0d3c12a4eab81223aa602580a09d4b13543858ea49d4f1354752c5410a6135a66b78d9b04c635a26b7c27904be35ba751c0731d4302bc7114e9f829601ea74ec0af09c204a274dc4191d053a6634d86970a553a5e189865d0b293a5611e80649d270b7c1044e91826635f40538e648ef7208c3bd4e8f8e1614c2370c6e10dda1982746c05108213a0e741807885031b4414081571bcb176c6f2807a9d1733a43ff4e8987ea0fec1914e87884610a4742c2dd05b600aa741cde50bb505de0bb8dd89d03162420841a981ea06a4032822b059d39fe40487ac9cd3007c009844300fd390e1ff8ddb064610442098217086211340158463091d35fe121810500c935f6033802d028a01da0bbc17702f60c8a6b1c02d00fa37942ec4ce99012206a299c347022114be299842d0a5d0d7e075848e85f30b641cf82fb05f20d7c02181ef015e00aa671c6ab0d1e18243804c4d8396378a44bc30d0612066243ec5430a111fc63f8841e90e710e4214806f1cd207142848e7f10e621f444b81430282313244bcc53027e35f243ec07300de338a439ce7f1c8639a40dd81bf038a2224432887d10e61c9425d888e90e721cc444843900e610c429888970a2a35fc674834f1ac539fe1fc8e689cfb0bbc1244ce399c6304c0ab8ce69cf30aac112861e9c8310e421885311cf214aa42cce4110b139ee3b18d3d909620520edc1db1a7939e60398071079e03bc0c7435385a6045c1a94e7785a60d4a73ac30d0612063a739c7d110b7216c42c4e71833639a2737c4cf02d6047a736c0a7023d39ae72e80789cd301bc733c07101391f7642587dc9ccb047c731cdeb0ea939860778e5f88b6124272ec75f0f9e1f9272dc1fb00c91f5e3eb87d910ad1ed642187b48f83216c3e04e5987b20aaa72bc5a31cab08742cb4e4f879a393a729c5650cc139460ca82e69c9f08641554e4d87b6188a725c15518350b9e16882e69c83216c41e482d9c8208d23ccc82d0f31392616c86c106cd391e3ea88419086210217fc2d705fd391630d82ae9c8701cc418c2d9106139063cc882d108938fe16b833905f506563d9883e8323064418c81949c7b04f46074e3b835a1d5c71cc84b0f09326e64d814119711d463a887d698e7341c63981331a6d20c61e5835e901f20b440747538ea620c432047b390a21eca3dcc7530f720c1271bc7d50f2f210c3cb480b90b6202a415c82d105532660a68c989c6b19641914e338d120bf2349c141026632a22c1c6930c0e160a718c2d90d2e1b04330454b8d22152c2c04e2f85ae0be217ec2d705f938b61778208987f38ac6b2827f187d38ae133826918ad35261408d5a86a30b4c1a84c379a9230dc1378d3c856309bc2df85da855f0abc18b82b09c53039c0874e27839e08a23b8c8230ee1389622d847e9c47136c09442f785ae0bda710c9c9150a0dd45474e1f85b21aec1b24e1d8d36039c22d848e9c371a5433d89a09c330b641af4e138d2a38622bec6951c2515de34c82210aa61652089c5770c8e15f2085c113061a042a70cc3490cfa1a9a70bc0af02512696343857293470d1c12547df902e120e41d87de88230ffc208447b88f61924241424d8c8a195c23c424984920c2c12649a186921a9a4cfc9a1133e268c24b89a49c2b035423f4e1386961a9a4d0c9991342126c4cd4999894212b44cc4e11805e09cc03c8e0f859638363ab884b0f55382e03682529c1321243ce4e078eb6381641187fc8e9f1d3c3d24e038b8a10f23c8c8090f21380626e86608f3f212c3cf4dff853e021a6fec0871bcf379c3cf4dfb89c210f26f1c02f1bc601e603380789bf3170c14d8252810f01a40434df790a220ca6fac62d0bb137ce2df85d89be31e7442487549bdf1d543b0c8490ec137b607f83229bd721243bb4de98ef2379e42587629bcb206c404875c9bc707946f0c7590f1f20ec3c74ddf89da19bc36b4ddd88a6189a6edc699043a0c8a6ecc4570121375e1a18dd5837e04426e9c6970c3a3746112859883c30c9c16881e106fe0b920fbc0e7091d07a60f481f70055) (ReplayFast.packedGroup 6 0x212c3f3400d90960032404c8511065200e428884e8f8721443e147cd90121f3222cc82308b11fd641d87f48f7b21243de47f39092207a3f7c8491005190641c86408fdb20d432047eb906e190222cc7f308b1107e3f6841e8fd31fac20f47e78fd2107a3dfc7ef083d1ef63f3841e860b1efc18247bb8f7a0c123a6c7bb060900363a6800c99c70f1c6714e558d32395272bc6991cad0d7e231835e9c4701cc71149a18d2a2682095c0730255049e0398126825b01cc096412f80e604ba20ac3ff082910361ff840c9bb301c46ec409180e202421b3c2d906cd0d9616c83648e2f1a5c38b412980e604a2233c40108cd01fe037807e8d4f1a5435340b985ba02e217dc2d705f5165e34c85969ba31a646e845998d3216622c9c6990b25078633a81e08b2b1a642ca441387fe104a207c3ff081d1556201855483ab0b6c0ea41f78d3607da246c69b0919125634d8494891f1a6c24744938d36124a329c6531d2d386e2d58e1a9db3317476bc09917d9201e41188069ccb019c09c80a71cca01f274fc323020637de17680d69aff297c6d14d6f889e10f220dc4d90835358e0b9816f0645346e210842d0a0920964048824996b019c2df826f1ac52b4e2df8d6a809b0134027832294bf09bc6b5481b88e232da3fec6d109f1094e1298d968f5b00ec6bf4757860a19046fb87ba872f11b427b420d847e0c8a102c20d002a0812129c81b072e094c3ab47a587fa0ce41a180d68eaf32d476c84171b5634946d4853b029e13e43fe88230eb63b5c68d8c608a330604191441b89ae1982129c39704a63b6468d8d251b5605646308e9f02961d5c42587850a7a05da129cd1b072e34941f38bb1175a36ac7568ed900e2111420d841918c2329474f8295054e0aa43ae8d6d052220243d687a5058e0954604825304560d3467b81c90396136c0978d4f002602dc0598203092a0c8c19c8ad30a32297a3cec24306451df63be814b1db91df6615813f19a91d7e3a7877c872f1d7c04a839700a601c40be8ee10c56111420d8d6f1dfa318465a870b1cda01ec270879d0eba35b467b82bd10121e94604477990961de271cce390286053c66a4e399a5a04d467e4d6986820ff23fcce390ff120562dc85b70a9a16623afc397196a36a468d875e8f3b111421b84e10c4a33dc14a879d1ad91d7e692814f1ad2105c6308ed70ebe1f3c40088149da308ac1634397888a13541cb80531d563bf2669c6a10e950e5e029862b088a150477f8ea51da205640c386c91ad2334c1cb4f01807a090410643979a4a33dc6b683e7072d3bfe0298efd9b5e18b46d84cd199a2309c60a813718bd33466688133029a33c2668cd1f02823342620c27b18813bee4258756849307e41244ef9880210f2620c26318813a760398e9c9def12bc27d4ef58da2176a706ce0d05993bce38682a90c493bc66cd85089ddf0f3c777819686c70b641ea8362981f303c0a58135029e306a607cef102ae050c6074ef1985a04fc66b4397869e0e5a777c30d07f93bb63308ebd080610f2775c3e705992036421880c9dc33b84634814302aa306474e8c0a9dc304fc0a881571dc11ebe3e787ae9db309e476c4ee78c723b9a774c09317d93b9e3528742906720cc32043978836105c1cb4ee5807e02bc06f4ee397c60d3c5f44ee199fa3a7465f4edf88ea3af276ec13518313b6e0ac8ca49db3097c6bb4397872e04846f587c69daf106c03d4ed5826a051c64e4ed18e163b42769c53f09ed3b463a38741068a0ff40c682a90a6210dc31247cb8e8e1f2c312405380a6365a3b6c84b0ed93b3e18c83fc9cc31a6c7304ecd81f2031275fc7470e820d141fe44918d3603bc24847db81961dbe41d876e8eef1ddc42487da86c3086415641b185b20d82029c1b10d92014c65a8ebf1b56112468d8c869d971ddc42487829d7f110426a85410a06346c2a084d517621114643844b1b623a943858ebe9d8f0d2c191478d8f9e1e3272fc69b1cbd3af62e685cb0cc1014e0d8805319693aae0be8e6c996b36bc3688da8994b01c4755417787ce06ba029cebd036232940bb8cb51d5a31846d58449190e01c42a38ec7086e014a763c6c90a1132d6364887d89aa21f20bbcca51d7a06c42148427196a3ab46308dab0892321c2a3805380622eb45d886c9088a01e43ae88090f5a1e946d686391d8e1894311870d0b163b24186805302ed3b2674483230d4a1d2a763c41b08320a541668d6d06e2095265acca50362150c21286c9088a36b440d8c87089636c4736870b0c7206ec3a34ca59d7a32946928c611b56112464380711969329665281b10d923b1626a8ec38a821422760c03b00c93afe730852a9d6b0bb41914ca588523af46528c611a4a32d60a58eb4994b02742138ebd088a329465a8db10e163a9404686250c7236b275ac09d0142012c222841b18c234946d5807b07ce1d743ab880910961eb43c282cd052a02440ac83949d5b36c42238daa996b106c6308d2500f60f9c3ae88090f5a0b3414d8d6c8363365c6b78cb503623a8604c8bee9d37009c21e4e8f81ea0362736c5451d1d385e38a85309bcb1c2c3124cb59b5e32d46304d9b8d760d82695c4030cc106c66b781b0902b14fc27c41b18362349440a8c87053235b240ac3e708320b343d5884b102a3afa676c8490eee2f62633c34307f91e761a78c09072e)) (q (ReplayFast.packedGroup 6 0x1a2c06c43638d760d8a7b3c5470a113d962e485c70cc13d8e06b80d91ec31a2c7174f5f8bfa10f436484c109f53d7634482fe9eb7029c09c88349cdb170c0e58e6c9eb33aec3f84f57883619842e4843c9df301c422b86350b8a15b477c48058fce2012787c5c5089e18d47874f4b89aa136c6cf8cef08923d2a070c025040d036e070801301b53be62b38ef88dc71b8c3304f5582e202427a9c4e30cc13be621f85f70dea1b8c20d8ef90cc13d460b88e809e9f0f4c40f4f4d8b8635aa7a5c16b01093d2623980c49e8f3bec03e4f4580a22e8a7a1c6e90cc13d0621f8f3f8dde17da6cdc75d0eaa1d3c3b08d9a9e7b00240434f3b805e072c03e8df10e053ce638b87469ca71d5403e43d787ae1b0438b480f8ad6394a182c80f06093cde6f88e0a9e6b1b2427d4f3388b6123a798c77b083d3cbe2e286350bf53cb626481229bdb130c27b4107820e37b2795c48b01e537ee2618dfa8fcb1f94794cebb00ed3b661308d6a8207040c76c40838012020a793c561039617745f08e0a9e4b1d3c7054f238e1614aa790c0a7027a047a78fc0e901da00aa781c47f0a153a7e0458de71c15399611582ca8ba7174c27d4dfd8396382a206c589081937ee29c84f69bbb114c6fd4ad380a200aa52fc2990b0a1d8c043458580d216fc3f344eb853237f477942539c161e9c3f841039b46040c6ce84eb15a6094c2c28da514be32146cb805717471fb46d04a5f8b0a369452f8159082e18ac2248d971b3e05d4677814100f61d543b08deb023e001c6d080830e16162414a8ddc8b0b111c2258d9f02fa3212129cda309d62b4c7818da5088a2e8c6428d7b04a616146d04ba39e06369422284491b2e367c3158da10e1620ec2c484370c3d2b4e6d181031b3a297c5d18f1b196e2b4c5d28ba900f62fb40a0803b020233bc0b9816f015e368403c802f1a9a090474f804f00c92e8e7328ad39e3e368c0818d9d14be2e945d48ad31e362fb465b803b020201ec0a08cef1d0202bc21b84e309ca036406b868b0cc2368403c802f1a9a159e0e8856695a7368c56987551e3e040c6ce806717461ef278fcda309d63694781c62d1af539b61528e0a89d713ac73647cb88a2015c14a809089d7040c6ce8da309d6105c2248d9f14be35ec3e5815902ea33bc0a0807b0eaa1d846f5811f000e310404147cb8892367c52f87cb1e0601ea3e5c419089636942248d9f1af6297c222875d19d239fc2ed86c90a8a20ec38584370f9618e46d044eb9b46297c2758e651e113c760e7802a89d7368c52f84eb1e11218e3e288629e37054c016807c89d7368c56984ea9e33138441d4f0d88e61022275c1031b3a13ac5d18f0c974f1c2c3a34ba38982130c41d8d9e89d7040c6ce8da300ce36942de8ba302b22e9c6bd827b053e01ec04487631a7a1f9c27585da9d3f010c74f4edd904a183a5d3c5bd00ce1d545d38f1719dd2e9e0ba8d9f09861ef25d1cda31b4a16f40818d9d00ce2e8c5d38d7b04f60a7c76e807900f600040438f030ec6367c26187e69dbb0a7c13d85bd0eba1d5476e8ce91cfe20943b085db05960b34737860f010e02243658213077a0cbc34780470f76217a78bc4c90f793c562648f07814e048a781c14102a633bc74e8cb69d0302bc094458580ae3a02081ce6d020611142258da51b2e3c0c0288f068207368c08185851ccb368c03387550ec23c54642817d02e2367c7328cee9e2b0564789ceff1af53c3e2c486229e0b05640bf81731b3e33bc427c4cf109d16166d18585020735ec13d8f0881f703ec08183229dfb113c20745859cda3c146d18d7b0c5a36943ec8d9f0eaa297c3ae874f1e1e3bf22b3c5670b0a1552787c7611e1d3c363aa80670f793c167828e6c9e17114402b80909e0b35fc7848f0502b235ec3aa87611dfd3c166bf8f0b1afe3c247828d9f1af6368c76e8da518823c32788c0af01b13c366cf8ba91e193c3e0b58efe9e1b021c04480451b2e05ac2278cef1c460d7c2074f0b8ec63bec784c03100f13c166d18d7f1af63c143ec8da49e0f3a046d04f0589aa150c14f8ea50a621bfc7378821104e3bec3b480790002021a781c08100ea026a77fcc4101113bf667784db02560d346b58ef38b7e3bc614c82549dc309040324edd8eaa1d843ae882500ce16f414f8e6f0112145c3de4eb98a623aae36083d703613a962268d969d2f05ac41a8e91800e0212737c5bd053e1842736cc85012e2fb2732c4cf1ad616fc3de4e2b80ae1fb270bc57f0821385623884089bf3025c6424d9b810e00247054c41853235aa4ccc2d91de121460358e90909f00b4732484b84f23102424c4571de5210e2e68eb89077114c736483988ae3aaa41bc4531c2d20d60358e6e90670974715469382721a4a411c68b1c291a4625d899884a301b4128425780da095a2c0c6910b010966036825884ab01b412a470380da37e21aac2d306a91a7e346869e8d1f1a3c38147018d1e1c02092c06b02490476035811c824701ac091412180d6048208fc06b023d0226034808885c70b4417142e585a20b92041c0690105022e034808a810b01a4042407780ce01da03dc06700f501f6033807c903f0b646cd47ed889e3a023ecc4531d491f163ec87c48f371f643cd47cf90861fb23ddc8430f751e9e3e787a68f271f3c3c9477f8f9e1dfa3bac7cf0ee91da63e787688fcf) (ReplayFast.packedGroup 6 0x40c68e8ba5175231747c28c8500e22fb40258d9707fe1144371803b072e04cc0a68cef1b3a02bc0158e23030e06040c2840f0822123c11084750646041406c439798ba0e5c0178d7b00ee1d743a78ba29da711b47694df58442154c0ea4ba3974635aa65ac5611bc52e8e1cb8c5d04e6365c7c28c8517da012c0e58ba28dc73f1462e8cb7020634740a28f85190a365c2288da118ba0e5c01781031a3a35ec03b875b1c0a1d642418273196e075c7c28c8500e235ac1458f3b196a36946d186350b8a1b8c6ce84731e1a21e44f085571ebe17e421286c90d0613f424085370a76116c7918d9e8dc7136c3714de38b7a37d2371c39718ba35ec13981d71f0a32140388ba5175235ac1458f3b1b4a32d46d1843f0c6a17142fd843d0bfa15ac2b284010dc532d60e5802f00ee1d743a782730ac216fc6f18cb50576382a6fbc0f500c91e7611d879c872f3e146428bed009601c462e81031a3a2e945d48d4d007a365c1ff83971db202bc01581cf1f2605346ce8e230302061419181051bed3e4e62e8f85190a2fb46a68d971db235ec1cb80af1ad6098401e83ff00e2012c01581c900f61d743a78ba38e062e8c6d24ed998ba32dc0168f931f0a32145f6804b1b2e11446a6803d174a35ec62e81031a3a0514016839707fe01c45d484db1afa1d743ac874f0ede3f3403280f51f76368c76c843f037210f46d28fbd016e3edc2b88f649f772fb46a6803d1f0a32140258fcd00ca03d46cb81031a3a31746be87590ede1d743a78ce91af6051401683ff00e209ec6d087ed1b4a18b42de85d90aae3edc7dd4fcd97da3f346a6439798ba040c68e8cef02660e5c3ad8fc9806201da1cbcfc91b3a040c68e853f19de132462e81331c0a0e5a7e4cc5d020634746778133006201dc3ad87891f9e03d47e48d9f02ba14f40d64fc99f0a32146cb845107fe2ea45d28bed1f8a3f246d1843f0096103c03884d5090e10f47ba8f649f9f3e146428bed0096353401e80651f9b09046d04fc998ba040c68e8ba9174a3e146428bed1a9a365c2288fc519de04cc01880770eaa012c208803d00ce36843f682410f5a16346d280650b7a03f41918fc91b3e133c7e5c4470f793f267c28c8517da012c0c68fc781220f6e1ed8ea69f8b31740818d1d19de04cc65b80a71f6b00b47da8d7c9f870cf417d47758eea20027e0c4e507a606c27dfc405124d3ef67c28c8517da012c0388fbb805635ac7dcc1c90e053ede01280a304120b7c0614fb58eb21dbc7c04fb3854e0aa41914fb188ea3d927d7cd7b0e0635aa7d6c15d035d062e0c58fab831a0c8a7d4c4631d5d37b629d8dec9f2731746ce81031a3a053403b875b1c0a1e243ac876f0a7e32dc23780f909ee06b426084c902b23e4c6774fa7800e03127d2c0af02593e8e21e812d0d8606c27d0c0b1090e119a7cfc1f300553e7673b87c50c813e6e0ae84cf023d3e662e18e0a8a33061428c4f978992056c08f8ecb03593e4e62e81031a3a36740a68f93196d3e5600d82089be316fc13782571be201ea7c9c12901463b362378ecc9f23379c0444f8f8912119a7c6c409095612cc0d641b987fe06e27c5c1650a7a3e267bb81ad1f0f1e243b24f8582063e0e040809c9f0311c47664f7f81fa0c8a7bec05b06453dee0428da1089616246d24f7788923dda7bcc0a701893dde0b280849eeb10fc37a84770a153dce2e28ddd80e637727b8c1031a3a05640ad8ea319dd3d2e285812d1e0b0f5440f4ed7867a0442081ced70205078e2218287008201fa0dcc5c51add040e5f681e30372018c5f681031b42078c62e8101196e36740a9847b08e2272c6bd81bf14420b1431d8a2c9d4b397478641b99b2e2fb40f18101196e040c6d0847101ea31740188ba5175206e467780a70272031403b8d638ee21d6a0dcc051087e136c6b18e23037205cc0ba8505020e38746fcc58d0825358e26d843f020202dc0e085050a121bd423f498984e601e20f1cbed1bf22fb47b88c5d17da36846bd80311ee609046a6827300f21d6c70287551bd6090c6b1803b03c636747b180a3015e33bc2648141106a367c7528d970822169423684f7096e12e44c441e397da358c01d8c5d020636846bd80311ee609046a6827300f21d543b0875d0f22090c1158ba5175210fc6cb83ff03c611dc23a8e2f1eca035c00f80af015a33bc782840f087a13542474f05889e11346d28d9f053e3db20f1c103087e353406d82df1c5e078c37a80091e96142a6b1cc5d17da36846bd80311ee609046a6827300f21d6c702823b048632dc6cb8d631b3a054c2398dfb08f6367c4c2844d097a10442d28a2e9ac73174139803100f21d546f58ba517523c147ba8cef1ac6388a782cc5d04e600c403c87551bd61d743a78ba517523dd467784db01660c8c7bb8f0502553dde1a68d6b0532072c1284f75820610fc62e8f5b1b3e1bbc43e4f7397da3dd401d8f729eeb2fb47b88bed1af631747ba8d4d04e632dc01880790eb638140328f771b3a054c2398dfb08f6367c4c284b90a8a28a27bbc01318ba09cc081803100f21d64241876f0eaa37ac21f847108123de467784db1c4604b40de8f769ef311c462e8031014e04e47ad80cb018a367c0ef84b90a8627327bbc50902e6207a7bac03d1ee701947b8c0511b2d3dbe1a082469edb11240b580889ed707ac0154f6981ae))) (q (q (ReplayFast.packedGroup 6 0x1432041c26305320b343d587a90f3e1d840418fd6a02b04cc13d807aa02700c46a6501189c205d42964f2189923c82807c46f1bf540363bf8800a0170d3c3f887a704a9402608282eb01ad401e3ae876700f2000404250058b7e095a801c02d02a601da3f5c1411f911ae619786b88c031e643f545f98bf2109c300500189c204aa71bc02b1d0a087c19146b9846a38dc1f746b78d6e1ae421e4fff836a02340cb4ffd878e1c027fdc29b04a93fe602887ec9fef110428249a18e921d1c33c89a09feb1ac473b4ff38cde13cc36b4ff18d561c027f7c3bf07d93fb61de83ec9e47190c328847e9db317142fe4ec389aa114c21e4e9587ba1c5a749c4671ec93696282850d09821b246d1c7bd1026176a3dbc7990f6d36867dd8e809b3f10dc2fd4d9d89b614126cbc4370a0935ee2a08cee9ad700fc03f4d4d829a01da68ec4db025933be2298f2289eb107c70284f4996f05d47404c858d2a16c25f6cdfb09863b625d4c6ef0a8e142421b85f681933a4c0644ba582b602123c9c79310392666377850283cb072c0f2481189921f9a359c02d00f10e5e165808902371d843d4410387fe153c2a6802b08261044226835e801b2fb46cb805107fe0e5c01c800d00de040c68e8ba51752046c21084250882103c2088d9d029204dc65b8cef1d0202bc077802b025a154c11083d503aa0c8c1f1c1051d29046e6b58bed1b2e01441ff83970072003403781031a3a01fc049825b1af6321414c811b1b46078c6a68da10fda36942258e6d0e9e1d9c044815b02ca26646778d9f196e11342708149087a36742f28ec2823735ac5f68397001a00e46bd8093190a0a6403f825b1b2e01440818d1d0b7e36843f68da5089618b47f588130f52176416582cd0ab206741f180890ece1d8c412874f0b0a183c77986b30426160408d8e770f8a20427f5c2990ec238246ff80091fad3fa62c683229fcf11342084fe5867a04327f1c01900c93f7627081969fb7155c7494faf8b8a18927bdc1871d393d36216808f1d01154634485509dbb3b743df4f45852a0952774c1b10d8610f2006c00d1dd20e5a402c8050a393a7e13a8e9e9dff1ef477f4e9f8b7a106465a46e38b7e098c2ec841999d21efa006c3970206347437184411b3a10643b18eb3001a367c2618ed2801b10643b187dd17da0e5c37184431b4611046ce84250846003401f806f174a2ea474f8cef015e3a0409683d503063d14082804d064611b40158f13039e35327a2c397007e01bc5d28ba901b2035c2348f131a9a0bb40268f1d06453c4e01b856108113a7e20c87631d660e5c37184411b3a040c68e8c4189923b4a20cc3970dc611046ce8bed001a00fc64289991d3e33bc21280af025a0d346cb842300de014401581c9020634746208089082e106476987ff0e9e09646b54c419af631046424e9f8dc62fb40068c85133210847898d9700a23a7a789c3970dc611046ce84c9001a32144cc81031a3a001c08f8deb1dff1fdc7694e8f9c0a3b4a4ccc1031a3a056c77f8cee8dc732141cb800d007e040c68e8bed0dc633bc05789991b3a3bfc7a28f130ec61d9475987891e9a367c29d8ded035a11a47474f4d801a1b8c6778f451e261d8c7598397007e35ec03f80af02063474270812d069a3d347b8c41d1da53d363cf825b1de235aa7a2c0af089611246d28d971b3e0ffc2708ddd1d0204b42e6818903613c4e7898eff820634740ac81651d0213846cf499997da0e5c006803f190a1b8c6778d7b00fe096c057810309b6388c096834d07aa3d1477f87630f3e26640cb830d01ca3d8c0f18d6b1de6368a4ccc54113313d162258da51e8a365a77fcf711dfd1b8e0818d1d02b61b8c6cf84cf08923d343b187650ef2201c41a80070a7a3e2c253851c9e9b35ec3718d9f18823db2371cd970dc6367426481031a3a056c028844d1da61fdc3b08deb023e001c74fcf7b08211b8e1cb800d1af613540818d1d00de2e945d48d9707fe0144226843d0b763a7c23b84751eca3af46d18da50c5a0a7c70b86e29d3f13542a0850490370c740cb455183fe38ba006c39717da024c65b839702063474642800d084211046ce84730aa2367c22481651bda14ec2618c5d0fee01143f78d970a3a121420745519af632dc1cb800d088236742398421190a2fb40818d1d1b2e0144208840f08f6122c07c8da10fda16344c28da5021a0a7c18482b313ed003664281031a3a365c2a88d9f089205946bd8bed00a20e5c01c807f1b421fb46d2829f1e9a02243b1879f103600340048fae801b096c034800d00163a7c6b54551990a365c6bd8fdb19de2fb402883ff072e32dc03784e1089a10f4208840f0aa2121c2388da10fda369414f8fdd1fc311ec7efc2af13ed3f762708ba5175215047e24fdb820634740ad8cb7014e2fb402880351f0236843b587ed0ec237ac6d28bd91fb30a7c0444fd78b7e098c7054f058b7e382a0ecc12d1e0a04a2006c39717da00e465b80350eda1f7400680cb0812072416f81d90aae35347eac24104113f4e0058e0a9bff112c6ff4fd1865a1a7a7e7c79704693f3618e82ac9f5f096c7d74fc58a12141434186b70cc13ef60538f9a9f770f540964f9390061b527c2c15903593dde22d847c9ebf059429d8f889db3381420f4c5d9bda3ddc5d1c76910011b8e0ad844b0112183c4128766872f) (ReplayFast.packedGroup 6 0x44ae21f86fb0a1544a600b80290405449e22a8090a24b02bc0975123884210bc2ff51218d1238ba88fc05708a2104288ec69b01de0c8a88dc6450caa15e2642c699190943f621f86fb10f9428e072810ca14303ac87e41038c9e040a7cbc1371f2d13ae13184ea9e2f01ac78b4f91854a3e42817c25f21410e161c2902e975310fc5d44f81806a3e0279dc2611e7539be3168e6e8503019c1404195865a065283ac4c920e940ce2a290a2a01300d48194d6586d235926a4c27b1a913ffe01d90089e570f647ff4f0d80b23caa779c2631de5160e01a8f0c842b08542c1506b807a41aa88cc3bf0d1d42d61e290b4a04f113c81351178a8e40c27fac3c51fe93c660ba8f189e2b04f478a5115888235aa889c441211533ee19e8cfaa223039c72f45678b96159a1afc69b06bd443e21785fca15b10fc856510d80ca040404e50778eba170c83b510b87aa1f6e072819685ab136c28442d180620b5416887db1f9144261e682b2a20f1bec87b51058c5a183a881c4c30a3944060a68e8f9d1e404a87fc46921f143f6073848920f543ee3448572a1f300ec0808f109c9b393430f506f808641ba752c0311d4a400a3edc7db0eb11e1e3b78786996b09d465a50f789b6142a87ac17521e7138409450f1800e1e143b680c4a1df11c478950ed8ada081a708c29f1c212f660988bd88f1f1e3c3d050eb88da37ea874c0cf00553ad678e8eb4a1cf132c872c753109a1b5a695c4011a55438e2208f4b815e136c7a58e809f7b04c47de50e18ea621327bcc1311ef132de2708cb69b3b11046ce50df88b61232864c4c31f953e260b28f889e9f0e847a74627878a1ac41a888630e011886313842f0c4106568648195165d4376221807ea1b702bc0934f1d87fe016c78e50d981ce0432668c6af0dad303e6078cd09c831a2c06a8fc2886310e42188e41036e14c286bc3350d3d42c61e290b0a1ab10ec21880711cf339e415750d383360272868c6d510a6210434f50cf87a60aaa866c6650d3d432e33882e68faf0ccc33283710d5e0fb43eb86d4a19319ac17250c78d0a38ba417c751105d43163e08e769f9f3f3c3ea50c390b63fc2347c6ab0d1d43061e98366a17f0f4c312489982d6226285ece091bd60954128841d0016048a7c8c44b1f2239b26f0cde103cd42ee2a181c6a173142c2ab8469081142de3798508a16b1ac434750b386761a240fd82fca1631ac428a868e92af19fc4ab47bb808e01243dd50af867e0bea4abc33f0d4d24d619f867f1c5d224e1d4850a8f2f224c4ab84f3126908c63cb82309e4f09a42e182a51e4d42b637d85fca157098414c90690112002408b82509127224c27784f11281224e44184ed11251fa624187e8a1530ffc200903ca14f19f42be50a5844a0aca851c70f02fe14c2850c4c9069e41d43af8ffa8237022408d82cca13f053403d509d85960cbc166509b83961c0a4c4c02f1311426611c858d1c4d1be637c8660a12f015c01550958b220c8a849c11b0595422e020908aa1230a64165508f886a18a2846c185015e3e8a845c28300fd3fee2e18ffaa1130d1c1225087863a0912842c33d05ed420e07c81ac87c700f41f1508181ea06ca83fc435005541f60578e8109c6388c83dcf6908f2036200dc01b0aee104283cc54d0b2541de3a78256a0eb0d3c0a18122a0e702cc0b78128a0e3053c0bb506f85de080a836c3f9076941ae11b81cf040541a614c8086a0cf15c42b486609b3f10946cf410f867a035408750658426152a74dc07309ca0d6c74d506384c201e2830c85f0d1d417e2b68443050e3cba82ec207040a07441788660883f01ac2df826d069e107c3df877b0e9e048c00590048ffb053c29d84c30ff9178e21f84370bc6142a82dc27b00f141662b685f89e533ca4400505789c2121c05b8466a0ab406403e4e639cc601da829c6f10bf1266626a85411331414680c807a9bf3016c6fc4f7d80b23df2827c063068e0422826ce970ea9412e04c8bfaa093061c0975047945212c451f49db85c209c44ed5045827e3a5a821c1b1025935be1ff8d6e93030b844c0504182663f2281fc05708a2103a206c44f081940f60738eaea0770c6418481109d373a6c0965039801e3e5281bc1ab02b2376281ac025041140ce0a880769fcf09f403e4b03888201fa1c5ceaf1fce123a1c2c38507160de458149dd93ba40bc4ed836b13bd40be4ee836f06ea2b22563c5890c460aac02b848f082927764ee8ac707022b2a6b2c26b04ee35246b2502585b20b5c8174cd38dd6334a371c06d0dc535261378d4899f703548124c8b991605ac67d50318de6141a817c3f90de60eba74bcdeb0ec2112474b502d8c6e3b62815c565083520d67b688350ec6000c7a3502981d600aa813c58f0829409634582fc9fa31aac7f886d71006217235cc3bb0572084435c49ab82d626aa6f4c437084a18dc2fb4b2f8cd63f42414c84110512c663e0884c962710dc2168b0f8d321a5c30f49bd80b210424d6c04301ad26ae4de89ab06ee26b24cfc0a7027620d67b68de910691a464cf8691161e128c24e8b18961f2c4c2578b2e8d2312d434884a9161d408e0268064a043090404d501b88de406a80fc27b0c5a176a747ce8f0eb54076053901b1d2312e4062411f9d22047a80dc1532006406670384f6a02f0144207450d853e183a283c507084a)) (q (ReplayFast.packedGroup 6 0x378c8f7c81d1d76416a8f6c5191e15479667491e49f3718b46e64e638266398c7cd51eb8806074401551e985ae03728f3c5611aa947962b08cb503ca35e22e0c5c1099a1ef28c7d18f1aed3e6e0998f9aa3c709846bb51e1a0c635da42cc8590e01383e707905a89a3134c26890e4a3bf0dc416651dd86720c8a8edc5a30c79438666886af21c1350e13982611a8517662ec809523b51fb65f780570fda2fe28edc5d9012e2f6a413c447104d47660588478906f150c26a8836a3af0d3c7fd51d588aa05f4048461b8c3618742d84edd8b7a3b72806c4f7201a3c8227bc4c908e604f427b51d39d5e14d22efc2790da2177a8e8c29b0b86072c12944f98da2050c27c51cf851e0ed28e6ce4105f61a1428351cb879a0ab28e4c5bf1abd3b963688ee4a273116c0fb80d69d9704d489c8ecb2301469e31691a6a38f1a1c23c51c588e232ea8acc2ef22b2470e01289aca38311c47bc51bf84ba35da716c0f91c59368e13c86d11b451b0e3618364a37b164420a5139869e44e28ddc3a901b51f2e1f38eeb028e1f2c0d551b98b7e098c2ed51b7852a40da7e5c06d1f9546d61f391a6a36708ac10451b1869e04d450951af8b7a176a8d6c7110d8d46ae220850aa353009406f51a78536097c16651a5808646228d1c1e50fc5468678582951dd546161f3813522de12bc0d54105820a46127d5c03d0482012c03283e301fa3ecc6ec8e271f55467e7028c409f9b0c647e6519d902600148cdce091fad46661c18194a32f0724782519585ae0b6c1045193807603f405680d8a3231bcc2a08506a31f072c4198702a31b08f411b8322a317098c3c887030aae07248c4c20704120bbc148518781ca0c8a8c2c2ed13593bae13c8eeaa307037c0319034a30305748b7517f8a323a8a20fc4c90286107a8bec7ad1fd210428bdc071030e02bc0978f0b1e3a45e61e982aca27b097c89e517788a2103c07384110b1a0ffc03885bf04c61e442ed85570d9245d40868323031a3c2c14a8fd7039200ac0678208a2eb0c241a58343055a3c2c28f85270e89457e01e823d22bd45ce16687cb82b21f2a8b8c025040545be09a8176a12b103c20883e3091642528b6c18d1d6b0aa4785418580e23a8c05780df0302061475a45d98bb245b45a54ca988a232a28b6c5d90d321a6c02584131761079613a8ce90b7e07943c8516b84f23bd28b4c1c922cf0d7c0154df397ce32d45fe479184c637ca0f2c74f0f22079415d8dfca2c313248b345d98bb22d545a38071009600e4742ce8521c70ffc5d645d98bb245845f747938b7e07943c985dc9dcb06cc3fc84fc8f93030c3b787c89b4716f43168da291273b9422084db222a224c8715167826e13da8b2c0e50166388a8b0c5d922c12f8613a85bf17c1458e16f80cca2c3024c6305159850641ba106c23904192f865f0915ca2a7110487b4e2d828e06ca713c58b1c4d17668a985d901422fac8ac8e2ca2bf0bb410151599c56015c5fe8bfb17ca1144208858d22be18b45f48be304c60a6c89e800d17b22f9c020911305062fd4236853f099204dc27b87ff19d239fc3a78de305963f5c2ab822b22b12f6614d826317b12f865f08dfca2bf061c04882ad07a64002716ce2d17f5456e12f8135069e3fec3af91388a3b0574267851c9e6301ac2678f311f7938b65f5845100ae10442bf8e2d1f333e645fb513d87ce04d41a782cd217a1ea25abc14916ad3e665a28b4909962fa2716ce2b17f937b605789ac96af11cc6f64b5389b604aa402c4c30a7620122ecd15301261764637482780d644f22ecce2b08a2024c63885bd18a218b45a98b5700ae10442c685870afe103c1ff8c4504c60a6c2658c6b0916121c413860f0bb230e45eccf9917c232d22ecc09318a231c4622829b04c618b4615803d048201945ec8ca5055a0c241e683d3021a449460c85d90f560b341f3800d0dc20bbc1d745d98536098c2de862d1a7a1e7c2ec87031812155c0e48e2d00194496270912497b300f40388159030e06348ad8c19064600ac1f181c918161c0c3af8bd8904f0a6c13185bd0c5a30ac41088271a7a1e7c3d78cb50bb21c0c16682cb1872155c0e483e7045600f4006806504120cf4300c2ef0219132e14d826300da16f431684471dba183c26584cd1042209c69e879f0f5e32d42ec8703213a0b2c2af8559039a1804119515d8ac209d42ec515b830e063405c83e306453f462398fd0a2b307241035157879e0ff28aac14f0a761ff43fc8176a2a731b40498bf8835f052c0d7508d89b642328a8c4db1f49453e2388cc699af052c0a88ca6993301c4025803d1d091a4e3498c99028a054c66b4c998d26326464f4f9f84023e7a070c01301c145366bc834f1a09452e0a581571a594526264814109f1451e6a88dc31f3235c268fc425086e17f2654c6990d36015c20a45e3887e17e42f185fe994732a40ab8153194532a668f81511951451622d8478a0ef00c409f834f20ee01f25b8c46d08e22dc28a1c69908293e660e58f989eaf10fc7ab5141829a37b289fc43f0bee10dc281510f8842443a89ec4cf0f793f2e26185c31f9544ee26484c319fd44e6267815d024144de16b82d90765344616e82d9025903a607480e51359332e6888141199544d6343847ea26702bc02182ef01bd44c62728f52a25f1094896c4370bfd4236038908d1d45) (ReplayFast.packedGroup 6 0x2ac018829d17fa16f43168bef17f22f7c02b8451082215fc82d884f0eba0a546748e7f104a0b3480f860f0c1a0f8436484470dfe2fdc2a287470b421d1214ec25517de2ff402b8451082215fc7cc862d04aa2fbc02b80430bb209ec055803100ea475414a905b17d21d746748e7f0e9e0a72147c139104e394a12ac09701571764055818580ea0282055c5d900ea02ac0c2828f1aae26243ae874f234a0952147c03120b61d74147829703ca35d47fc8d6c852f0a5c6aa428f8062416c13d875d19d2378c8f28d58830b06148d285d9015606146ab89890eba1d3c03a8255a31e373a0c2c5d901560614018827b0ac2479c82d875d0eb21d3c3b78255195a05147c0800b1a9e38ac6ac87031a7d09562ec80ab030a15848f3804b00ea01c469f828f04aa356414bcff91a9d09562df803b0062416c3ae874f1cfe33a413d862d05361c0c7fd901f1dd60b3416581c9069a1b240068d4f07c208ac1ff83ad21d201920c2cd330ac2343a055c5d9006200f405583db04f6095414b905b0eba1d643ad8ce909061e246f18409179e2f4c6d8846908da12cc255914f1b86061468281331f1a06cc0ae83e71b924644006429784f600c48f8425584aa344c1ed82551a6209040558d350c5a2e0c5bf8b851702176401e804b0062019469284510822416c2bf875d099633a43a791771a5d032600581c90191095614b85d900620f6c82d875b1c0a1d743a78e7f19d21d542ab827b015600f4025807504aa0f8c16882412312019416d81cf03a203f41588d79172a35b42de862d06461144207901f0d9217046b8917f08d647d4006818d234117068a08d730b82053476945c1898213248bd8ce088d70bbc8d484751c3a11dc330818d06b23c2c1e683ae856301d48c481cf05b6072413d87031e0a2f4c6d88295064611442078f0b031a372470e914105610b467cd8dcd1aea0a6c14ece652315095614b85d900620f6c82d875b0f121d743e6874f1cfe33a43aa85590abe155c13d80ab007a01d4234846d08d60954120918905b6073c1588d79172a2e3c5c98d710b7a18b48d4901f001a0a440a583e71dd61b341028295053a190416f82ed0f8a0e4c8bf835523ea461422a8eda856346240e48703200a370c1a691a922a24534006425584f63e6c6e68bc7178609546ba42978bb202ac1ed87cb048200c482d875d0e9e33a413d803d009601c4032829716d62dbc6638caf197618b438183ff08a2103c8bb9168852f03d42ec84050062416c3ac876f0eba33a43aa85590abe155c0eb807500ce05141688f8122c6033405481cf05be08141488369052e35e46b68b930b7a1144207901f01ce1b24086832522ea0b946b987b1088e170214bc03120b61d643b781451f02002c168875b0f121d743a78ce904f61c0c7828db117a20a5414b8f0b2372056415e81aa84ab0a6c1588eeb04a91f2e7cd8cc308e21f2c6d643db8bb200c46998ebd23c22f345e5803d009600c43ac875b09061e24204846908e211b46d78dcb198a370422881850482340c032813301fa3e348be815902ba3c2c1ed8dc69d7b17648f185d9015634cc6e582410aae373c01e803100ea01e43ae874f1d7a33146bb8fb923113af601880790eb21dbc3ae874f028a3e040058df18e0635da055c5d9234a02ac652803120b61d643ad84830f121024234847108da12cc2558df11ff22ec45d691c51b523eac6d58ebd035a052c099800d226633da75ec15902ba3a8c67b4df1807a2f245e28dad198636fc84a81851b8a34040ae8133035902ae0558ca59a623fe469240aba34a155c2ec827b08ae00f4025803100ea416c3ae87590eb61d3c3b78e05080a02ac3158df11ff209042dc8bb1175a01942d986a10d4a35b42c58ca51f5603f46d58323092645044248ebd1dbe36a2652c0f500ea32ec0868145018a039400591b7194937c682d875b1c0a1e243ae874f04f6115c01e804b00e22f245e28dad07fe104420785911be2330c1f190951b8a0d7c29e91411aea00ac6df81c922fe3c1468082bd02663eb26f8d05b0eb61e243ac876f0eba1d3c13d804b028a03e4062800b1aea3c1414a82bd206d02ae20285d90062469482d875b0f121d743a78e7f19d2155c13d803d009601d40558ff904822ec45d58baf175a01946b680f505623e74364800d052e32ec1f1918901fa0bbc0e481cf06464014154834d1bb20f3c1d742978062416c3ac876f0eba1d3c2ac855f04f6051406291c1001602a414b40ab8062416c3ad8e050eba1d3c67485590abe09ec22b803d009601c45e48bc5178e2f0c6d683ff0822103c2c887cb19860f8c84a8dc506be45046ba802b1b7e16fc15881c922fe095c68086af069e398c05590e48f972f0c5e3803120b61d6c3c487590ede1d743a78e7f19d215642af827b028a03e406287cb2382002c0548df11ae909562df90e104a946966d78e2b1b953af62dc85b30d42162c19191a51092009421b84671d7946de14a8f049f3b052c1f391b71dd537c615882979e0a37c414b86af1f3947ee1a69150a3530bbc8d49188a2db0d3c85e509588a2012c8b690949a4708f46ed4753827e04cc69145c18b821d4a8fcd17f19c947de1378d5ea3eb35cc4138ce0a3e70fe40e3439d87960e7440f484fa3aa02445fb815902e2213c5f151638aae10148b18208a32f0a548cb51f19a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc711451f8a3e3cca921c27b1a851836238860ca48311cc0a990191e3548fe4d286870cb611e291ec4c3089201a474f49dd942627748c6523b87b20aca8bac03122ea01f23f2c0310fca1022849d093010d420e29e90829ebf05247af52398ede3e025a8d00302a62d4291bc24700c931768a0814d18ba20040008ebb1a9947c627291f09ecf1bbc7b3462988a61c2c31442a184f60a641505235814a026a919c289160548c63b08dfea45f39fc166522d8062019c26487bd0eaa48728b5c5bd0c5a45aa915c62d1dd548a60ba8e22a44f19f43534ba78a8a2e9a893c289205b1bc48164999887e266285ec04b224d1f1e1a790bd0f8e0e4a2a9c2210aa6165a8e8c25d23a13dde33e8f76834306847f650d983860d0c86c504385ca1edc1194edf88f602bc082807314262774126803d009a3b7c06a80fd064646340e7820900561a1c6954edf88f602bc1268f69015211e422e90429427190c76f49dd8cbe192c23c438593ba0e145098a0906da282a509c37f06e6284a6adc27d04ce356a912c04305de082a60acc5f180e04f460a52238b8e1552137c26f0649398626a8cef1cc21f627cac03d1f2a0192910c6b106a1487e21f86ef205948760a080768eff118c07580b882471dfc3d38122a437192c32f82d705ba11e406f5219800a1c0a90bc4531bc948561308324a12f01c416d82dd07fe425a909c5c5087e3b0a729c1011ca53f5616d82d70ada3f525a7c263169d2e5e5ad8261172d0eb614283aca42311fc281520f8e2e1d02754cea91bb14836142856d1e01482e01c865d0c960b6c16b82830416080c1208572a4130a645f0438187022a0a903c41d09f53f760378fdc83cf072c01981e69fbb00e45694d1186220c5416c82dd024e3f7468851378df644da902c43f0371467e8cf875a95a70b6c16e83ff15a5480e1ff82db05ba00ec5695201944e0ddc50951ff8ce233428fec28921b947e602e8110a3ef136c68850778df60a2489b5075806209ac03e90770eaa002c6f5907496ff09ac5bf51f58ad63d5a8b3c13319f102ae02b845107fe01c4055801b22cd47c6057835b0259462e0a7918aa3df1d2c3a386a50e1e0c8a8f4c0c500163c128f2cf330a1547863448660a3bb1d6c702853f09f947360ac836b035540ae2b5902a9bfb09946fe51c5885a142a8dbc33d239946a60c38090a2eb45d43ac513f8dde44fa8b1c43f22c5469637785f8a34313840c38128a32f061c8925191869a3e928c7c15523171b4427e51898d0a0bfa8c2cf651e79389e0168e26a2ff054c78d8b5196a21d6a7f3c13f1e0f00bc7f3475f8ebe3c1a78bcf170fed45ee073849283cf0b840f34de182a20b846f0807c973309b45cc51778ebe04725a8ce05201d2d3e5a88b4f064545d6241840899e304e46784ccb829a332a64fc0e51ec5326e64d813f02ae327a8b4c46d2281458e37d82d48df3147c24746e78dce1be271ac14d197d278e3268e34934f27944d3851313c533d61a1810c99b711d405880d882430474090800b083a095a3a9c75319ea052c66d514f9fba04b2664c47108da33228a6c6ef1d89439618e830b0219438605b847ea12b38dc1118322a06f1bbc2a3913e9f8f050474b41238246002c12b4fb98076464c06f82dd06453eb60ae8c789f570a541284f9d886e142a192c5c306493e6605780d69eb31b743304f3d8df610fc2ff4edf8ca211e276dc6fb0bc53af61a5810c8e9b01243a64e6587a2189272ec3d5032d335e66b800c9ca70b748f44e27828a01f26f9c6990d2a16da6f6c4c11d010c9601883249b370b5c16d820297a304b405b8660973b0b5c8ee405580aa389a5ccc34f200a002c08e4b8382ae04fc67e4b7f9f96055c729484f862e16623f6cf1b1cba160a3e6c5bd1eb11f2e22487bc8827014420947c58d2e18823d8cc79027231da366c025002a037a320c58b0c4118362368cbc8bb31e7c70545c18cae11fa2d0c6950d2e1d222a6c507214e1d2a265cf1d064511ae36483db8dfe1d1a192c44b054a0b466cd8078856344c409742a38aae1022150c0790eba1d543a787611e7a3c1212ac2550d0216e214ec46d1ae109562dc85b70a9a15ea0c6c34f027e42f472940ab80ae103a054c2ef1bd902960558d890156176401880a51a8a09fc0548cb11cd643ba054c5d9015602946a2827f17d6012c5cf8b9b0062025c6c08d871a2a1144715840f08221eb46c5858d00f216f43aa875909063c4c23682551b060c8c88e917f01fa02b478680a8814b02ac2ec818d23ee0292054cd85104e3392052ccb108e22fac01e804b17322e7401880971b02361c68a84511c56103c12081451b16019403b85bd01ce1d743ac810d19d21d3c3b78483064a0d2c7c084090016029405485570abe15642dc8d5f0c56401478285db0d5e0a8c1508756831b02ac5f58b9f1736025c01e804b0bb20f8c6c08d8708a2090403280fd22fa47dc0558d871b0238ac6c585bd08a210442c68d15173e2e6c2ec803100ea01e43ae87550eb21d6c3a784831c0a09542048557031a36148a0882723f2360a0c6c18d1abe46248cb8f0a84ab00c403c875b0f121d6424187551b0e36047158d8b0b7a1144208858d173e2e6c202846d1b0645fc6728133104e3e346c281591f8d02ae12a8bfb04aa176405587ed006247bc6f940ab84aa1fb42ec827b04aa) (ReplayFast.packedGroup 6 0x49ba00ad287079e28d419e8b330386005486d810c802b2ccc0e187370e7e4a149318e41067a19243a9806f0c8e10d42138c1300fe003c00a927e9827390459981c30e6e191c7ce8435067a498c942873f0ea601bc943855118464a040e1873d0e7e01748cc928c8c8f0cf47209263250a2ccc0e1873f0e6e1d4c39e92871826191c2a89085001a40ec03185b91a7604d46855085888617da323c649067a421432384430bf9304e19e8e4124c64a1459981c30e7e1cdc3a986490e7a17446098647210b44540864647867a01bc3238041014a01fc211809f00c60174843928c8c8f01bc19e90851c5e034c323807f03aa108c66ec0a50436017404f4c13867a390493192851666070c39f87370ea61cf49438c131842308e19e85511666070c39f873d03ea4a32610c5d10519304e19e85511c8211042a08c110a1640ec26b81f700ba018c2dc840f1b59303e680813500191d4e6078f9d182218943a98f410aa210fc2fe4c1188424712599d287079e4a149318a351c8206fc93890db1666303c2838d971a361bbc39a86250ea70a443a9800d1826304409a813f18453046608814b1999304e136929718424a3c609814b199d3086610814b19b94a5e1368135027e3094619928f8c5a0a6c56247538ea60032599ca35250e0f3c93890db037e39049478b329c7301bc0f192809667141c58dce3900192c5658a84ef09e22c6a58acb1509e62cca94ac05d23d70bd406780d305ae086c8f58433086a42a4932528f80de49c4720833d218e4a3c88a8c1f03de086c02e8dd6a51f0cf486381e3037e4a3c949c06325214a3e94383cf037e49c451a90db0e621cd419e90c703c601bc06780d3251e01fc211928d1f3e0174948c0a5013d4a3e0df87350e620cf451a9287079e49c486d8551251b16e4679528b88920a82552caa509e62aca944c421084a14c2943c33d25054a1619e83cd250706fc1fe5281867a4214717821b0c8e075293fc33d043600ac842803d02110636135818ca4fb06dc93dc3cf032549e61e682231739192619e80cf0c9146f60db92669107220c44749e586f62792725c05b089e46f2678d1ff24c5222650a8a1d095a285a441c883095a222264dc1cf040d307e21184330a091d4e3a98c1e982b392c60a8c9b02a633c260ace4b182949de067810c9f3b109c7ce5275949e12c4516527393c228541bd8a30a4e30cf4937c1bf021949b64fb8633145915de209840f089e15da6d3c7310e7a141a69bc6950d2e1d02690c3ff1b59341e2b685b899e7341c6908cf3026e369a683cd0719b2050c69b526b910a12644434d07829e04d468352699e3a1652749c5fd1a3e3a4a933c3cf1861499623386c70cc1498e34b83d11739453e1e68699044a2e72618d14f031d307e60f81351861392e9318e4b1806050c6064e4b8276392a931c1511935192617d86490171453e8a78126a4c3291c50c837b13cd47fe11091fea47713cc2788936a3ff089c10d4a35867a0f2c51a83fc9473221c442849b112128d60db923b079628d47408e18946b10b421991fe937f0f2c0d849b3936626fc51a851b148526fe28a8513147126ce4da89b30a2226fa91dc33d07960bec8a4c645036143a64f289ef09da2782843cf9f2241086e06990e8842f086c10b4f938d5e0f147f8862710ba098c7c9504f8432023491d4347868e413c03190869ffb1ac43e0885b24420a6c7fe50f18b9a10f20d6c8010f1a06b277bc4c91dee45227c5c1651f1643c484151ff884a47fa92fc1651e651b660fa86d8842f085c015525d8a9e00aa92dc6670d3d291651584b1148949662418f129bb315846ec52578c763d6292ac2190565380e03884571c05494e38783d90a61365e2138d968cd719ac5978f93107d3d667ac8f650dd215ac2fc4f598bf617f42b585651eb149461a286a694e7191432a857a94cf29c4533860914e5493e32d864708f134260b2815b1a1120a6414869ea49b169472a440b86be00ac20580f1092518ce30487010c6620ac43051ff9c3206c405784e51f45466618b83090489048e09188009dd313847408fa50312422c7744e5d80b2397273bc1331d2e1d548204e3b82ba04cc71d90409ca309a47364dd984fe45d26b5c2a91bb130fe22182891ad520a6414863296331abc36a8b191ced1b6e0ef9198892b195432b8495063a166236cc33b218d18fe36c863f0db530de0fa893491ef07141fe48df81a238ca464c66b1ca22cba45fce47165d22be61f8c36915b22b446488af056e22fa464c2c1056a23da456c8df115a0aec46451d580ae47540504d7f80a2019265cc14d028a32e26b2cd651afd3d9e21f8f669ab70ddc8ff41a18662068211cc2731ab5015611c80548faf0ee43eb4e6f889639ba7fbc5431fed426e12e909aa44715a49114da1815e3682910c3c524413f5601e8fd49ca700ec72951278886449a7d0c4dd1f4120de0bf8836a19b19f48a24fa9866a4332795c0e51e55147e077851e81d703ac7d44ac7889e2b1a7d1c0731f45390e7be8e4284a701b4129505da32a41727dbc0131f6d3f1621b8fc4a49702bc6d08ede9fef13547fb524980a245f27d5c34d1f563aa2923cfc300c947d62b291f4a44707442c79222883316f420c8de2a48b3934155501f8b7a407a8eec42f0bed3f66236814d23ba404a799c44b1fb1016602c80b3081e)) (q (ReplayFast.packedGroup 6 0x13bc4ea49ff9f4a47c47a949fd84c630d24fccaa5139922b62778adc90e721cc86a88ac9113005417980cf01a60e8c1cc83a505ae1a648a78b9d044219cc21d86c71a5647fc4568872887710ec83f4673887210cc0154061802a0cf416b8673038619bc0308da70e7e0fcc2dc8ddb0b5d0d561aa8ac290c3005417980cf01a60e641d2833d05ae196c924917b24c90d562028abe80c319cc0e1833d24ee0cf400a83a50ce6070c337843106aa1a6c85490d901a60e648a883a3111230442a0927d22f601441f98e3700c10d565e486730e56005433981c3067a21841aa468d80722c0a030c06116061a32430c2f302190d5600a83a50ce6070c337843111123e741d18399067a0b5c430835505fa034c1f9865a93cb490c457465b88060b5c5ce804d03a600aa218c42913c90d5632a84030cb600f482e843106aa279621c850a911319cc0e18ed690c3106c93247b9846e326a339c1bf002a0e9433785068863108c2148355807a017c7b54109802a0e8c0df81090cde3b6a084c015074610c40db867302120d520dbc03921b9042616b833d002a0e941cc83a30212498c0df912f224617e47d2812d025600641e7911d173a14ac321819705fa03840db863705590d564308015074a0e8c08492630ce60b5c19e9123225e10c40df87b906aa17e434683cd173a1a6c31d89b317ad218600a83a5074606fc369863290b30bbc0ea821a8f730f3c88e852b03251b4e31d85f88d1b027402e80908ce700541d283a30e7e17e2319cc730c6630740a68cd88cdf0cf406a810c8c6718cc6394431837e3b5a084c33d037e042408643b79c6a329a084c33d002a06fc1d283a30bf20c5c084831f05ae013431d8431076e448c8ff8647882236b2319c137028230ba084c0a1187e04222cacc53187609746234431885210ec2ff43b7884610d42ff4355a2464a24896853086a7054c8018d63019906de04881b700c6005419e81090c7639f2169ca47145613b451d42318852108c10b4015867a005418b928284230f0c1a941678c12181c52641618856423a00ac1610e62058439b8015250e0edc18d928524c628d416b81671d121cd419e81111c82018c25b8a1710b2290a0b3c015250e08c49318a57146a28743589285140605841db81670e6a18cc5274167943a280c006816713da09e412f8277056e3124625863b149d059e52b86b10db21cd4609416185a6390451a9263250a4a1c1db83cf002a191c118833d0cde15440b382111bae49c41aa81011c5e0a4c33187410c76091c2838889086219cc2ca89b1146628bc0b089ca8ce726d451f89cd02c2290a2cac4ed1b7d10c65188a41095a29521aace41063607bc44191eb00a21d040f783cf06aa10c42978db50c760a42218c31b1c8245ec218929486ab143c8bd89b285a70cf43378231250e0c6c9318a351c820b5c33f893505f607bc744811100ba399c8f5421193ee26a44f98a07140a27f44fd86730d5e1454276868f095a217450188030da6175439d8a0082cf0cf433785510c8e005494383cf076e4a149318a351c82070c39f873d10be059c4fb89a9140e280c4fe8a010ce627944e190d7107a216c3478ff10a1e146c301860513f227fc0fb865b0b7216520b3c33d1c8215445228e41076e217c3368861149e286c4dc8a5302c227944e841618d5e0b4c3468211066a435c41e87c110b61ee43478ff102c2059c667829b06a92186720885f0cda218452b89e513ae084419a90d7057620b24f2c1f500c64662430c5d50c12338c430862f905618ba42fca310962295237ec063022119be0068a351c820054939866f0e7a12ac4f2466f9c8228d400a92730962287452a837b13d91926334866f14a908ce19a8211046508c60df82311c821bf46d386488dfb1cd439f85068c930cf41189285002a191c32484411fca44542a886fd1c8201bc94383cf076e498c51a885f0a821cdc0888f9d1822142c031805d0b721894049843324fe286400d8c8b1471286651c8d391a12325a42fc507142e290c36c88598d62216237ec23100de390419e8537236e141c60f9115218e06fc0f791f9043508c600a9287079e0edc18d928524c628d4720833d05ae286434290c703ae078c37e8e890e6e1cc439a86a9166621644448c23136227dc5198a2f145a272c8588211066a0aec118885e90b3290c4fd8a29147e28f44e686690c12216486b4c2394321a1419e90c703c61bf435487350e620b5c943831b1d1200541db928524c62ccc2568c1394ae280c52789d3057618ca599c33d218e078c9494a19802a4a1c1e78a19147339044d884b1095626ec39e89b494334a147208015143227dc25884ab14061cf44fd4a19a4c6005432382d7250e0c6c7448b33182628e451a9285076e192450c833d1c8201bc031805d1846421c93f928103de315c12789e7080a278262bcc570e761cf468586b11a76272c4f082b524d934ee25584051475342e51984ab1485315e62b8a57096228ca62bc6b118ae42d442e87c306a24984202927298af143c28a8549208d308e069806f1c8200a421191eb051a01fa51cce4103c624d402e8e39215228e250cc87f1c82285419e806f00ba421c2028a1898270cf416b928706363a2408849e5942e27945204b33867a0b5c943831b1d1204323a9c00d18ae097c6254647946a4a1c1e7833d21b6) (ReplayFast.packedGroup 6 0xe641b48b9d041e085c2eb8231046a04445488b0705a73ea419a882c82230b4c3328b2b02223fd458f87c3229e21746718af085a71abc36a8b1910a60f144208b2b1f522aba11ac137028204f46128d19187e3282118c2c1056e2aac5578a9114fa19948a78f930c0a2a9a10bca7715be2b6c5668fa9066a1aac33283c5107a211441f885b0f32200c38082350c5a1b52088c3c50c0a3fd44318ff080bf00541f981c30cde01841d2833d022225044a18231155a07ec85980d3019e085c5ce82450c9e017c42c4231802a0da41d281c30cde0d44088839916121cac59685750f2a059c59483a315ba19241f982c1066a08d41078213173a1a645904111802a0e941cc811102ce12c458641118c921cac39f801507e6070c0b383a502222cfc1188b9d0d36126c5984231867a043418f8015074a25dc4bc83a315d20cf406980cf23fe085c2768b39157a188458086070582093c6b341118c920d44218872b0e7e00541f981c300c20e8c1b483c50d6220ac41e86510e0221743e18ff5026e050409e885f05a62e7408890b30432034c0678621046201fc61942d38d12193c5b28b4d05de1a4a088c015074a0e8c39f872b07e621cc0e1833d063e0434088801505de033c069872b0e7e0fcc0e1866f00c21a241d183a5067a0b5c32d82d30d2613b43108c3290bf1cac39f801507e6070c19e82d70d32376c444465182ce00541d286090c0a217c3288aff229e2cda42fc061002a0e9419e885f15f62ad40fd821900c6091242fc2d7229e376c540482b8f82216c430464986a210c4395873f038619bc0b3801507320e941b4882b0c9220f43e0885b10be13cc59e88611615217e5938b050d623fd485a8211022a143c93e8a6890572cec2798b228c930d44218872b0e7e00541f981c30cde0e8c1cc83a506d20cf416b86491056217c2798aa904322e7434d84a51621217e39f84b1164920ae41584f315ce2adc57e8b3d1616376c1278627166920ae56c8aa915de2c9c5828ddb049e2c74313c60b0c4d192600a83a5038619bc39f90d70cd2199459243518e7e059c0e1866f24ea00541d18167038619bc50b8351002a0da41d2839902ce070c33788db10be1abc2eb86d50c9219945174351802a0da41d283990746059c0e1866f0e56236c429884d10aa21043e0882b115a27044e786af1f520d44501914f1395273e00a81c30cde059c1d28a550ca228c24e5c2c11f52175c5248a570c0a18c24e0c9ed1f5227ba456c84d10b60b5c19e8015074a0e641d18167038619bc1f9872b11b6272c45689f113820f147f88ddb0c0a27a24e5c9d514b2376c1e286b10e02181452548ad909a216c3e0801506d20e640b381c30cde1cac46d86fd13ae22b41e28ff1229e18144e746fd867a070c37e48db942a12c450e48ad93ae22b44e14351849e0f041a848ad849e4882444cb9d044e22240864861802a0e941b483c50d6208447fa90b50e020454287927d14ce29c48a7860514dd194633490d68aeb1ac43e0885b04223fd485a8a6b022a143c93e443183860cf40868651002a0bbc395873f07e6070c33780610d120e8c1d2833d1f3a150408890ad0862193c2bd4431802a0e942188c111f3a0bbc06780d300c21a2419e82d70cb6106c43085748ca3005417780cf01a61cac39f83f30386059c030868907460e9419e811100c6017443988890b6e2f5432d857885a742a416941678e7a005493882ef019e035406980610d121cec34a83a307320e9419e82d70a0e375c4ab8e1b020216741f9872500ba21cc32d89ff0d2619442ca89cb115a236c14a8621140e0aec68b8ce71b1e04cc0b34a0794ee12ac53c49cb98a6311c46d82950536188463a48db939612ac56088db09d9272e55f88d509d922b656c84ab15c516562ca88ad04e609846a048ad9a8e099c6b046518cb6141c16b88ad13961ee4887917d0ca2043c1608d5f189e27f61338d448ca31944614813718311ee6344857a8d2730fc2bd4651999605340a082671999191e693916718c513b61e692791c6d0b4e20184231d2615ea087ca2d147a13b452841098d2627f460d8c0d026230b2030c109021e00541d1810919f603543458061067a0b5c169810d07e2041c328847c85a700f43dc41dd8ec21daa084c109002a0e8c19e927101a6033c17781bf146a01bc03f842303ba28e450385b51bea33720eec2d3002a0e8c93880d3146a01fc51582ef019e0e9419e8647147207746aa4a3980c608c41224647837e0cf40888015074649c40698a3500fe10841f9872b0e7e018c02e864685a728d400a83a324e2034c03f842114560e9419e82d307e63754031805d0e7e1cf439585b90c8f222432341dd915a07744e54a35837e042450c4a2b80c204246e0801507320e8c0308a3524e2033c08480a5237a436c51c82ef145528e656789e714c2045c67e4a35a4e200541778061021237042b08d5093fb27f471e8c0493fb052409b8c02915f22bc13a89fc946736248df8d56945728ac6b082691a8d28ae13a82631a81286e0df86fc9433029404e4a1793da12c44f04353805a0d4a503cdd7037e005419e8957021a0fcc39d872500c6017444485b2940b0fcc8c644ef93f22bdc2778af293f313cc2788aec85a72c5416948ada1d227e44568ae493f313cc2788ad4939728144fc84f109da272a502caad1566))) (q (q (ReplayFast.packedGroup 6 0x19bc412842119ee3fe47468d050afe18b42de844b0a191f467b3863b10b1153688b83f90de6151c3e88f6709b2153444187450cfa255c35383af06120d9a441cf6709b243f488b83f90de6151c74a83d7038e0ebc1d8828519f5153631b854c8fa30fe4379854719ca02ec681888311121d143858cff005a025c3e84889a22e0fe42a3867d0afa1a9c0e38097112e13541c58cee8a9b151c3a5854d174e19f40e386a7012e225a441c3f90de6151c31e874b0e8e15344ab81c7075e0f74724487399ca00b468180a50fa31f4463c48639ff23412430c1c100c9217e672905b1a05185e30b874490bb0fe45d34859a0562ea21b7c46906dd21160a9813919f920b62de87bc905710e42fb47d1a51633823e5d12f0a111f0e22480868f37195c32286c51e051b4e37886d28f330c3418481968f2f0304173443989ae10e421691f48f2b0cb446447778dba1ba469546e58dca1bdc695472d8d0a0bea37ec3170612092a349c3cf032d13d6261844709e919ce1b383ae8cdf135485b465f84f6378c409881d0ec23aec6ff800120b5197605781d88a4b05c47a88fc121b5139e230852509cd08463578210848b0d0410c82448cb7023472246539e2a1ddc2c1465184c2344a327c4371eea3ec2325c06f0072102a324c05b0b221042310c287222918062df826d1de91656130921920c515d62e285490a9f114c31b8de489db01a43e5419d833a3fb223ec3d9230d0fa6338838305c90d1e1a381d703290f1633f90ae874b19fc19f82fc81e303c4814438b8cfa38921c0c45b07150dd612f8ffa86df155c218433d814e3e5a192c5bd08961fc216dc2670649034e0698b54819f033c2618bbe80bb2e6c02e82db04ba2e4216dcb8900ba0b6c0f18b5504c22e4216dc05d05b601d41b742db86ea0cf402e825b06260c4418382db062a0b5c1d285a90702082a1d2c05d04b60c4c188830705b60c5416b8203070301045a78b5a867b017412d8313060e092c19e437580ba096c01e8d9b04822f121b7c27b172d0cf632e864b05ae15cc10242c98a76440a119c66504661e6c42390d6827b0a7c225909280bb017409e836f05920cf21b7c5a30ca50cf65cd805d179e04f4115862b16be0a7c2259093059600043d58b47175a3bec7ee807916a90b2688f8bac827b2d1c02e813d17362f1419e8b5f06222f3c1648313055a2e4414d836f01490cf602e813d17362f145e782c906260c44040829f08960acc1b78bcb0b7a00d419e8bac86df01745e78fd517122e440e587030f42120c23880bb0c96197c16b836f03be11fc575436f806a102219ecfdd16aa0b445c842c980ba2dac5a38bcf00762eb47ee909716aa2d7c1928b90842f0b6416b83f9075d04f65cd805d0c560b6416b8bcf067a2f2c2de813d07c2085c164819b06de003481283af176e1c6c39685db10260dd4193838115322a5445f8fee87030c9c1dc83ed0faa1f44420885b165e230c55d90c921690dd616c82d711662a0c5448a8d21920ccc7f78e7321690dbe16c82d706ea0dbc1c0437585b20b5c4e2836b138d0b2609e8b8107ce00341f483e105b20b5c1d786f30e661cb45db853f150e2ac44e681491191085e09e83e105b20b5c3648217075e003209ec2d905ae0dd4006813d0d920b2439d83ae859304f4006805d179e18ac325865f05b20b5c1d28a85151e2a7c357832d165e232441e883f0176200c6ad84e905922a8c3938a9d1bbe11f454d42c990b61f047fe9221216a0b247e587a8874b0c5416c82d705ba0fe4394873f17020e945418a8715122a343578665138a13c40cf86d714b62134933808d1ffa29ea1d2c31505b20b7433883a5152a2ac455d86af13a613c40cf86d714ba2134933808d1ffa29fa1d2c671065a2cbc464883d107e216c40183a515322a4c35589c709e21b5a1d2cd5b029227344eb853b078a1a3a09ec00d05b20b5c1d2813d07f21ca439a8b81157a2a5c5458ab90d620f141968b2f13aa232441e8131218904f61d2800d05b20b5c5428a8f15422a7c379871b065a2cbc5db89c91546232441e813d0d620f1486243a58e761cb45504375874a0b6416b8e2105b20b5c39a8a9715160dd44ea43a585b20b5c1d28a8306fa27121d2c377071e271a19ec63b1789085e16c82d706e20e0c54141678f2239ec83440d39fba2eb202ec05d1789033e16c82dd098213248248b7680bb01745a3406196be0a645c8405d9ff22eb200acdd7037e005419e860100b9017e131928e80bb085c00a805f02ce018434483a3074a33ec81880d309da017406744ed91061e5c2ca88d311b212b447140d3880610d42bc857b0c76070a067c061067a38cc06780d30056153c3448a1b0af213b431d857a89db017c0b38015074a1d0467885b6842f0184344801507460cf4037803900fe017421184ed1c66085c34944ed867a180400a4431806239ac20443518802108c2848480840308040f9868905ae3e7c21d8673066b1b1c6954235862e091a118c4e11f49085e2a7821a8387108c2fe857a82233e74856405f838619bc0b3801507460e6439f872b08620d44324805f09e61bf40888699042e29dc56f8adb159a2b5c7d483c50c0a430c41e421789e60e8c1cc83a506d2175c1188b7d174208d40a48d1f16e63e945b341118dfa10c41a8805f09e61924395801507e6070c33781670746) (ReplayFast.packedGroup 6 0x2862568c4030ae616dc155858b055d2b3e49f8acd880a257a437c40510dd2b2e16b86850cc1125e2468a77092d2956672834f1abd0dfe487837f11c9235e47288d50936235a256c4030bce15ea250c4a1145642a42568a5495870c3c18d83fc955f1a0c52440bf817e222a2c9c40307fe154c2c949658c122abc4b846098c12182c4b24ac1879e03946184abd9b0e3e6c6e54abb91e61cfc4774ab983fe1ee2552c435084617dc2a885fc856b10d421184010ba217dc2b582b50c7d0bc621a84230bfa0bc24b0c96f121a0e0c49548c7954a231a493c96112120e0c4934ab7918e17544604553886a005c011801d0856009c1ff88d30aa6187a55ac8cb032a23923dcc4030f712ace201840105ae4782555ceab06ef2aac1bb4ab18d2a1a5c3a144a992be21bc254894891c316ac47042a5854a0a7c14d8c7e854b0a946404a3b88060ffc51d42a5854a357a435c30d063a092a250ca2b094212d42578954894321b42508870892f2ac4435849710d12ac65588497094624da558c947095e24ca246c433080210ac1ff848d1d5e03bc29843378a1211e2198c337066224b224ec6710cca243a24bc49d092e21b253ac2192211189e4b984b712b1093e1278626948f15846c443ef86660fbc3ea88410d3e19943338960892310041ff849091c310d42118403148e19ec0fc85fd0ae50e364b78435084617f4470811314ea075c486838d03291a4e0728692929f144c4a74aaf8c0e25aa556c8470ea22aa2555c38306e22402554c32f07720dc437c4aa787720dc41f54aa5916a0e0c45b4a478806291a54fc033153d0cd61e88334894312b425041fd815a07f2457c5c9115d2a4e12f91d68f2f0a2476d46778cee1e5a2bbc0510aed0df607c8a9284230df4108434b869638a2551c03f1e210156153805480b7016c84c4649889e19222d0c5a123dd0a3e016828e954301b48e84a9f84fa378254ec4271f8920566f98814953705147da4a9982923b3254bc5411cc12a5609f9074952700d48e04a9188060ffc92641db923a239447d824f03b52a0e5418936951f05ac66a4a8d8ba20292240c423002e0ffc6cc864723fa422c5394399880219f42404391872221e41be88ce87230e441bd887e856b13a424041db91ca243c0148017118a080c15a81da84030e641004335886a10cc18d83cb06692a2e20088229513250c2028960950f12944a6494592c610144a24a8587fe2fba47ac8f5080a23c2540c8a5080a227a279c4f315012a0e202895092bb2574202893c95030ffc65e4a7f88021a2c24040bf920e030449b40bd817e241405e886894fb10cc21184010a1629ee33e847e833f009c219812d123e25640cf88a894f30e9484583c494ef1a0c20084789137226c060889e94eb100c87d4a718b52044a24cc93909322522537c4b1125929ae201867b0af529a6219867d06a1299e0e2850894c310d42158a5f879a399252ec017003a06fc03242f1880600a400b81130ae60bc41014a5b886a10cc200831b07a20f2c363880e94b300a400b90ec8c33100c1ff86191ba1295e755890094ab126c4a34a53894a248a528c435084616b42d585f6949b248424d89229497100c1ff89291caa22da524c6970d6a34aa1f4c32707d1291e33d8578948b1de43cf8b9894870d3c0904a41896e127c4a54a158866285251fc433085642a429a4a3b843a166251cc68b05fd0dde4818377122923467df892086db23441b6837111cd2346468837b125d28d651a88d106e6240a51ac36d06d6232a518ca31119e0e3448f4a3186e60ddc4734a2f8d1611fa515c937127e128620083ff09761284434903d1265287e00b8401004e040483d479388aa01c426f90f084d309a43c941fd81fa3c320f7c1ef03fa00aa50ed20106d60e0c50f4a1780e6136c9024a15804e04a2503c1752001280e7c3817693ff036c8ec80d693e332bc1308cb0939b305427181d88b2f27342cb814b029e051c60649ef98da36fc7528cc293db137483349e988e232fa4f2c56d17f1275e5688a75058a2b2a4eac40324b9274e22484c314bd04f6316827b027a0a7c0008e0e8a67018c29949cf9c8e25da3dbc3cd05c706fc633422f865208bc3db82e2939b328c2cb8c0502aa30b24e5d15f004a04122cbc9cb1972165c62f49cb9946309a4e3c45d08f1271607380e50a6927061a183cd08fa0c8c07385348df30b141f546d981de1be21d4c3a90db125de1dd83ea92830ce41d183fc90ef1354284401f9efa1052008c01f0022035a05fc0c1017e219a0cfc117033e33520efc87710f6077c44648e382120a2405246758cea077c82148db8d32089419148d99cea455a469c61f044a18922cbc149029e301a2a9c5530b2e100c01548c98b8a18d430f48c388ea11dc77648bf8a7a051407c8fb5000e3e22459c63b234922be31d86dd0bed0a8613d8299054216fc00280011c16379c83448ad82ca0e5a419c8ad13ca312c4198c3c915b279445748978b8a10fc22b8b0f1a56106c701488986be1a42415c50b1f3a10cc41548838eba2622439c6f105de0a14836485f850a17e2088c6fb022121660e491b2908b0a148c2466f8c9e3e72088d0ad0c9e0442286c4d90a1504e609c850d17c515362a390b68a1b04e46728151001a2dec5bb8845028a335401685470a9a1f44681887310be029467f875d18f2)) (q (ReplayFast.packedGroup 6 0x92634b86b5034202fc1ff8909080a24145d68aae8343100c2008aca822f02fc8718aaf0e3e234205fc0bf21c6199a05fc4030802045c16f80bf0e56092419381a1127e1a1c71883ae83430c9c1248369022e10043ca81a1017644d44a141a18346045c05f872b04920da4193832f065a100c59781950f2a20fc42381d70176200c3a88303056a06842bd82e70d0e24f2181c3690aae10d421181130ba217f4144863f1d4a31b20d0cb2f108e1d4441f88030f2a02ec0ca81d708060ffc15a857b0d0e23c46e985b704320c0c43481a1113e0cc60468e58856b100c20085d10ad60ad41f78e310d5e245a197c403125e24843438b2f032a1e5441f81d70176200c2bd82b50af10c9e05f872b14de068c19384b112d90c9e08b80bf04920cbc258832706d212cc43883310faa1ed433b889086630b9c1f588fb077a229c2918f2a865f0af416282c30962239447d88c5043207e4197806321110cbe2598870860707041a342e7857a25da124c117017e1cac124892f001a0dac755891e84931cac12442d38802471a124c2df1556003210ac96d0bae239205fc627022e09244aa80bf001a0e3c44540bf965e20fc3d9832d0ce20b7c1b482e70176085405f4249896e10cc21183ff0a1222442788da8842b10cc1a84117822e1cac40581a30846045c34b8435002e2acc382833106721a242018017003a0ffc7178aa503f615cc40a831d002a21b208bc37903461a5c08b821512062acc3608705122a09241f4836d065d0926344840307fe092210ac11706f20b4c4878379022e0854169c1a30d2e100c1ff8ab30d121c14169824983fe1544124857885a71a5c55986c103460fa4197838706e2233a124c30b0676205210ac379022e068c1698249155608540fc8eab12021abc61083ee85a7232c1c3800c84930ccc332869f08060b4c45a81f90af209243438063120a12d443342d3921a211c3a88aa914ad045e0d1837906d2045c486849d1206243c199869f108e1d441d188b5058a1be418182d287472434199869f107e200c201840107461abc4808e310d0e0f06258890487470da420183ef0ba2175c46581f90af61a1c4828ff310f50856487890d08060ffc45a85b7058a374c1d188ea822f0da42ab81a30d2e100c00b8ab30d121aa436087090e0a0cbc1f4825b157207fc8fe85d10af216dc1158361022e23bc1f788fa822f1254496892b122a24a4440866507821b5458c8853022e203444e82150922248a24ac3ef12da259c15e86071a96359c6268c5887df199419990d0865f1a5c559870508060ffc6e98a3b065e24ac4b688f911820ae41d1432f8d2e2acc3828a3b07fe100c6e986c1065e23bc47d88ed11622ab47d4432f8d2e2acc3828a3b065e0af415d88b6865f0ffc201869715661c142cc820f14761c1c24a86c1065e294c496432f87462474462832f1f9e2aa21d1c6650666273c34f437983461a5c1ff897312222acc1bc892f0e0e1c2438283a307de125454343ef86d225cc199868912de100c4b483e9157207fc2e885790b6e0d8447e82bd0c0e25dc417863087471a2420183a307d207fc2a88579067616da1f4c689086a108c20185fd038615cc0fd85b687471a5c55987050d82247c20183ff0b320c2c2a8836d00190de634b8ab30d82247c19c83a306d21544473837911290e8e0d184350846005c006833187f20e8c2fe8ad683471ca439386db0a96068c1c1837107120cc21ddc1f914e10cc634b8403080221ec43f86c11c622acc345888c83471b6c2a5871b034618ac198849d0cb60ccc36b888b120e1ab491d83bb07d220fc59743e988661ecc40183e905ce1b542b080bb12a20d46343835087770ccc35789190d3e1e5442381490ea20fb41f783bb11e51ab619986ad033a228c24888bc8daf152c0d186db066212dc32dc49d0c562554448890f034e13c419386ad033a0fb445383bb0cb623ea356c3270faa1f4c3da88030cee0fa436b863f0d5a1f7e78987df22b9202e48384b7121d19b688d863b14e5120654184ab14550ee648b840512350cc624086db0a961c6c21984230a12202c4aa889115ba2474566895f034e13c41dc893f0cda3344492885710e21d4419883ec90171c6c40584330846142449284a0911b2214202888c89031b6c38d86970866108c2008ab30e0e1b042848481101607dc25b88bc924b035453f48bd894a251a240c027086604b44aa889109e2120425c88708903224420083ff03ee252c2408db3036a144c453480b897a202a436c06517dd202e25b886c8db71c6c31341a38346152e49284b712590fbe36090c10cb628520d1c40308021c6c0d1895512b20ccc33283ef1016254434f8405108e24dc3a88aa7123238c4345890707061b6c4bb88bd11e608648bc43ef92aa1c6c4ac86650666017434b854b0d3e20fc42387b30ea22a9c48c86c11566241c1c180bf2195068e1f781a3096e2b6c4534953802e007431d85a9014a027c0cb80e500c9202e31c8d8687df0174520895507de152c25046678d0229222a5c9550666100c2008aaf0d0e2564718866512321a7c7238aa687df2554199805d12a210143338937155e0fbc34f8303077620f4479880b0c32152c4a94add8d2e100c20086c11c622acc3458ace948312dc25c8a41215221c256dc49114810e9e2118017074e1bc41fc8ad780fe) (q (ReplayFast.packedGroup 6 0x25041cd90e30d8e030419685788183005c0e281f907e625040e1802707ee100440783211436035c79180c08387100c196857a832b08ac3a183690aae10d4211842b0bfa070c33186890d0e0854089859f0c3e0bc41a38195127a25bc4b8890d11f21e544b283c71fa106561b4819512d225ac485820111b9065621a842b0c3e108c2fe836906da250c4bc88fd11ce24442038605056e065419982691acd0db621584350c3e0db430283330bae12c446a436d885610d430f88ff11d225942eb82b71b290d1e0528a7486670ffc6dd42f192e625d44b6896704221aac30286d50c5e215210ac68903ae15bc21184350bfa0ffc55a8db704220e340ca85d71221084610a89728387108c21a85fd080610ac1ff81c30ae6075c0fd859f156a187c178819512e625d44b68967042a0842178c42b086a187c1ff89111226243448585d7042318146dd40238652045c17890e30045030606082110cca19a44a142f18806190c6f985790ae60a141784023817e0ca43a183f30e82071408b84350866100c200802312820e6c3638661065b198c34382110183005c01380df0866108c28589731122243c49f80c109e508461e08017004e037c21984230a160e6c09683690f2a2cbc196883d107e1f043d98803066619dc05e88e3122e250c560821111350cce43f8885112a11cc6684023817e0ca43a18369022e10d42118403002e10041788f5900461ee40e1868700fe20cc46a88e5119621e40608794865f10041ff84b1094a3abc49942018d56175c335402380460074013820122510ca605f83a70e92045c34084030de215cc2bd86f1002e00741ff830f03823b845f7430f8846422c50c42e7802e007450c8861246908be1ff8bb283bf06ec12482e682c30ffc5f9411787fe2fbc690811702c2077c34c85b50482018c1878017004e29dc79186f31ec5077e871811702c21a0c20184010cc21b7c53b41a386fe068a0d0c92d122a240c51a879482c334840b080bf022e10cc21583ff03421d043a2863b014a08bc0ef9111064f14ac3498301849236aa127c3290ce90926124895b129e22aa124c2491146144445042498a2a146c4a3423392c6252428d88a483bf02fc0d0874502c208bc0ef83f3001908be1fc800c83bf02fc0d087450e8218ec08b84330846005c0138a190a1201fc4a080d708f5068e4b3897511f62394127891c834302fc21a84230856068439f85f70b72068c0528e4f0c49068608b80bf0342058420183ff0e8618ec31c80a503be2a2c1a382b50b6a18642cc831d041e0c2c08680bb049208cc4af892d121e23ec2b082b9045d08ce3ca8911121223ac2b08232849323143ca88b483bf02fc08b81a10e860cbc31d86390c560db411582410342286405280170802009c1ff82b5190e077c2a0847b1ed211e20efc423002e0ffc6d590df1d5a01fc12d84a90ac235146ac8d0d053e22b20b0c0bf022e10cc200842b07fe0da418083270e8609241b6832f02c2348431d86390482090c052904f1ec2495418c83d31cbe474c1bb8dab12f2253428d88a882c302fc1938743060209241b6840307fe395c11581df022e05841998dcd1b0e34a41f38a4b1262182c4774333865e14dc1b483ff0c76090412180a51ec2249c15a8c870ac235146ac829f066623f21b6c017003a0ffc4364249817e0c9c3a181df0a6e045c014801707fe2a2c88889271b5a2fbc31d8639014a018c15a8c87041216d42b086191a8a0924199829f1ab10cce55d838311d50c9e0ef830106d210d421183ff0e7e17dc0528333013e018c1934333817e100c00b801d07fe029404f806506820ff418b83cd14c2068c2cc8dcd157a259447c41df817e0c043a08745065e0da408b8433084600a400b80270a12189c199892500c60b8c10483cb025a0e44146863b19e6077c6aa43338866108c28487410e8a017400b801d004e01941a083fd066a3da423d432f87fe36b404f863b01490c0608b843308460684284819d87fe06720d0c3ff0a8e067623d8a1f17dd045e56781170902070425e8350822f02fc4a2811703422a245678d210c7602940ce88d10e7e12820cec6650866009c19983bf0d3e20f4423885b0ea24464287888d071206741f68a81034a06441a8910b02590b9e1ff8daa83c3123429541a1959e045c39984a0822f02fc4a28acf086a10ac08b82e711a20ccc1df83010c062c3c312836d080a496c41e883f10b61ecc38086a90d6206841dc89051e9e078446a4301817e2514567895d0346164c25883ff127618146dc42e7959e045c39b84a0834716e451d85ae822f2b3c4ae843508460ffc2fb8a89022e16bc1bc4117959e2a2433280bf128a1aac4ae87410e86164c2dc83411476180c53088f706d212c449c85d50daa214c426884110b6496c1808ff0817f068c05f811705ce2b3c1978a8912ba0ffc21a84230bee0de66db85d506db12c449c432f865e02fc1738acf0346257434b840308020ffc2dc85af1ba628ec301872b0e0a234419988f5057a2e6c330866310510d464378868868f0704031809e865f02fc1738480864f16e46d643038f3a16e2173c1a3017e045c21a84230bee100c1ff8dad17de16e42d782410476018c2cc870b21be0ad42548561052d0ad61ff8dae84932a1c4b94117822e02fc34b8403080209248718aaf0dc200341b58eab0771) (ReplayFast.packedGroup 6 0xad42198423002e10ac0138a1900fe0a0c53580bd025a0ebc392873d022d02f61b480230d421a5421a84330846100c200842b07fe0b64718839b0cc23a6c1ac80bd0e72045e24680d58a5636ac0c88248817b10d42158e7907fe008c5f786a1017e005c200801d0856009c42180d500ca035c548847f11a2251447a888d06a202f430481a5195503561ff8bef0806018c85485b30b320c74107818f147e36ac1198561156e35646a2824f0c5a243205fc3ff17de02fc50c80230d2a0b5c20184010cfe198419f84350846035408b8e2f02c207ec36e85fe82c3005c00e806514b215f208bc0230d2a0b5c20184010cfe198421a8433084600a421586e51d3617fc2fe85570e76169c39c866d076214240fd906f069a058206ac0bf00461a5416b8403080219fc33084350866108c00b801d08560ffc06a86e51d360e7c14286c7074a1c8c39087070e1214242fb88e100ca42a44118dab01fa064c08b819f910e222c2898874822f0ffc0cf923b0c8d035634a82d70806100433f8661067e108c00b801d186e154403288af0af902fe0118423002e01fc05f81e3051224d205fc017084601fc0118a790d2a0b5c20184010cfe198421a8433003a009c05f806501b230dc1d4839f0d8e1c8c19b40bf802e108c03f8ab9004629e421980fd01aa005444682b52152234405f8a890a1603044ae8739150648ec0d38d2c8183175424c40bf911a008c34a82d70806100433f86610866009c37086df0d7604b458d402383422a1401181170182179c20186810ae616a439980bf002e00741ff8065036a123451f83008343008c08b80c10bce100c3408573095a029431c87330e6a02fc219842b004e0c3c0ec82af1c3e06841ef81e103b5068601180c10e6606820b0ccc31b7e194c68040c18046045c06085eb0776045c06080230bd62ae405f8017003a009c1ff8d210c722fbc0528065215205843a282e70382070c07281db0a820b4c06f832f0c1a24fa0edc023022e10cc01389531f7606420e1c4330846100c215802707fe14d409485491b56142c343857b0506068e6c08d6d1a4a33dc006915b1b610586854843308560ffc39f81bf064d03060118117017e108c00b83ff02c20304011873f07f20fcc0d0c0bf086610ac246852b0046045c1ff8dad1b56254c12440c18046017408b80c103421cfc3db82e3037e0c6419a83cb0a66005434384a103b506860118117017e108c00b83ff02c31d146d685a90c7601fc17340c18046045c00b801d07fe36b45f785a900c9008e05f84350846005c00e80230182080c0d085b703461d0c3a085fd038a058403292908347068410180c10046045c00b801d07fe1a040d18d0722522fbc9238423002e00741ff8bef00ca040456b41a3840606842db8df30182045c05f8435080610ac1ff82550dde08443bb83131736166431282ab011a0c5420083ff05a63abc0d1873705e209a415f88d6834710cc215853504922efa0d0c2030182008c08b80bf0866100c215859f042a08d4121912103861a042bd86ef05a608440d08749091a0ff429581de8343018c00b802701ba1bbc21584350c3e1cdc0d0877717362dc449e8921058623520d0c211045e1cdc36e86ef086610ac34d83210a9214d45dd904f0362068419781a2845f1cdc2198027037a00340948e190709084618d83110eed070e0118117040608d41218435017e030421185fd042208bc3438319038508d610a8117004602fc8cc822f08061a042bd83ff16862d043bb422f8e861d041a088f6842b080c1ff824117dd06864908473034108463a1874111ee0c4419a42038182008c08b80bf086a108c2018029002e164c10887430e8217f41f481c50ae6044c4d28203042a0d041fe8319079628c4197890e8423045c20183ff0d0215cc1178bad0eed070e15a832f0421030605f81170806030434085f10af607e42b98023086a10ac1ff823506320c5c40a862507b20a441948ea103850ca6219840108560ffc8e941c3822e03042f88235017e1a0420185730af607e46f984010622198436f81c30a921d22134c26911710bc6526892c846b02fc0e1811701821a0420185f10ae615ec0fc85b71be610d400b801d085608d403280a505e22b4431242f18e92070405284030802009c1ff8599063a0c4c33086df0d7630c451f854884d3231424d88ba846b09a406081170d02100c2f8857b03f215cc6f9840107fe16dc2cc83130cc21b7c18e8bf1049a08d2134c0bf022e03042f88681086a10ac31280a5080615ec0fc8ad08387045c20180c10d0217c42bd81f90ae6008c05f843508560ffc05281c3102a18945308ad08387005c00e83ff062e0b8c43640c18046045c05f87430e82071406081c31ad207e41888a5b0519070e01180bf0e861d040ca80c1038a2b0c08b843508560ffc40a862514c223dc18381c3040108d6236832f127d080621a84330806100470c86c70cc2203c2b7828c838710cc013833102510656185831711ed058621a840308560ffc3db8c670c4a213a060c0bf0e861d040e28023022e005c00e8161032a01943db8c6703860c4419a86870181070e2a9859312ea25b44b388c511f6181415d8d92832b0d046b481f9046903063a18741038a005c00e806518ce0c641974023822e02fc21a843308060ca43a18741038a0fcc011819503f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126e856800c8933050477b449796de2dac330442b8ada0a1421580252449125665b8ce489233dc4705448d828232721d4c3a920d112061308d7488f309cc1308d3e88cb056486d443d80e602bc0154439a48a188a05cc465017110d612f82711a7d0cb6187832d13d910ce6408c7f04be0032215c2ef1359035606a859888473bec3cf859487e30fc40e3440b8d9a41ba1e0c10107810cfe2ab833e880f1bec42f4403887e441a200c6fb050a0bbc1ffc3b3076a0f2c1b343f38b8a18dc30f43d3850a0f4a1bcc43f0c6e0de21f7cde90dd20cca1f6c4c909f10fae0099034872317241c843e9869e23321e9c63720a50f1e26c824c878307843ec8cdb02f23aba1dfc63b206d0ef636e874285031b449038280877708ac162908100c90ee62e2854e875f136c22091630a12179473481d887531d9c14c922e842b150410a43a78e2a18921d1c54306fd0e7e3778d370fa10e66177806301b50e1622983848723137c126438f88aa46a21c6c61d0e850e1e020806f015e3e940828da1069a013480281c900550e1626f85cd04990e0e8459133084a492a19fc76d0f3e032619f8005800a0322197c1cf22f1076e22b843f0b8a18d41878b0f03b640ac19741218ef21e7c090437f88a6135474c844100de09a42e688c31b2d0de62e28f3e8407171431a820308ae2c3a1bbc25b16050dd61f38e2c86db0a6c3e3436589aa115412643598bca19ba1a8c0a31531093e12780ca84cb02bc6d08264868f114c5898e98867f0a6c7eb433780263f8a199c453056a0cca19ac2e108de03e4063433388a62c3c700824c866301ac408432f8df617da0f7c625011a4a2200bc01703dd0cb600b87928653005c78f4327802e4252078c01701e10c8600b864a862f005c774421b802e086a187c0171c050c0600b840a85f7005c7b942f9802e484a178c01723e90b9e00b8f9e85a7005c64c42bf802e3d5a15ac0170d6d09a600b8ec284cb005c7d14255802e3772126c017087907a600b81e88057005c01542498e161522121c4d709b2419c8974235850a4162119ca9306ea47ec66a422f84ca39b20edc0170c6a10fc701843903b508a600b908d011e3a8a113c2990249085654b8504824b0d3c267816b1eda1d8c3bc879f042a04920b4c25f0b860a7c0348a930e9e38243cf87670f7e1ea44108f331bfe3db4269909d0c2205a43dd9060844b05646f642198b860a6c12f902f0992002c129421580160942108c6c506c9083e31d8f40840f1dbc0634203802e17142218e030c6a10e47a042018d321f120f3c26503cd078626a8d7a83bf098c69941db8516367a0e1c159030e3c8466a41a78dba3d0a00ac0fd00290696103820503a21a2c33041a38d1638fa0d0c6511e1103b62308463037249a2072d11500de136c00b80af007e3e940948da1032e1e6407280ed1ed20be406b419f88da11c4659419d99ee36046308d6d2156321a0c7c1b52145033628083b4818f033400180c682c3122c9244117802e136c05781d91b423a8c220803f1f4614247a68521037a1e6464f8196821310fc8838f4a81ab005c11082270055013e02782288183185c3a54029844a45e2013c3f90e95007610c8622802f007400b4023861a3b3a00ec01d07fe2fbc01180270cf21a5487180d51a55009e01480230866100421583ff0e5e06d407f85311d5e0c0200ec0230e32005e1ff8dad004e2a1401480230866108c00b801d018201941208935074a153450f40c18046042434a80270cfe100c20082d70cc200a45428433084610ac1ff8101036a070441190a9074a0f1429680bf1b560ad412487211c620ec40ff8a8901822572013c02902122a1404c80230866100c200842b004e0ffc08b8101036a07046d690a914fa04a4350852d1b56092471883af182a067a08bc3ff1b5a005c00e8a8500ca008c01380d714fa0e642d58a510b5a0ad4544895d06a217542598938821300a401184330846005c01383ff038a06fc284873b07f2042406b8bef004607145348433004e06ec09484230a12297404c88e1182a2232084c02907f206fc0118345002e009c33f82fb033a036206ac72f0dbe125a05fc56d115d00a601186950866100c200802707fe00a433c87190e5e2eb433087770d7604b4219842b07fe123405280d4817b0e140064029817a10d4219842307fe36b431d85fd0bee096c2ab80bf0a1611a42188c61004610cc21180bf0a121c8c21a869507fe36b435084030802438c33086c7017a18ec2fb859d085623247628dab17de005c00e8a5100ca29f407e86a50052024c61f82af04520c8c1ae81a2817f0ffc6d68023086a02f4211863b0bee17f45f78017003a294403290a90d421a9405f86950866100c200842b004e11e406f810d21460c5418c831d02521984084809305120aac10088430e0e068c6d54109821249aa05ec3ff017a36b2084c435084610ac0848e9b0b2d02f605e8023017e0ffc5f780a5056a1a8435286950866108c2018017080200742158027143201d40698661022e1b040068d8102c21424246852b049a36ac06f82491dde428c3a385ad00c9058621a842b0e721cf44b0862d02c20b141f388c71a6a2a4430f4161925e240c1c78880822f0ffc64380bf004610d42198423004e04b436387230e0e14246d58191001a33dc58d89aa817b0ffc01180bf014a) (ReplayFast.packedGroup 6 0x28443eb8a0881e702b485080fd01d203ca2cfc59f18d20554605459f82ae054465f4511970614446344599a26204a22cbd14501e51396866840e81f7192407d44b58e1615143a444b38d06451217dc97b136212d44dd41d380863c741918f7d2142103a0dcc0af0086492c06f4177a23a3df477e4125824a12cc221806f0b8a113c0dc81d305f2135c17d86350b12393427281768b1f088c1b384e784460c241e58e330769088e1d983b1067238ca0e9c4b3224e12cc17d806f088606e40e984e700ae088a0e9c635089e17142c48e4d00de110c0dc84e109c6074c272c31506262b1a0e9c4e503a6088a272c06f088606e402b858f09cd088e03784430372113c2e28f0f0c6a088a0e9c06f088606e427184e5089e171431a8b0f101e074c84245959d5642fc0d841d38dd2074c89845938b8a18dc4248ebe8b1f01bc22181b909c6139465485c50c6a203c6cf908500de110c0dc86370b8a17c437485928447162427382230871139e22785891192105435f84e68aab00fc86e41d3889e163c2aa81d30871164e2278b0f226221242c78555103e188c012808d024d15ce1a68a06896712cc092c12517dd15ae324843889670494259809a8a3744c40dc44b39c560bea1edc0571eaa028217dc12517f1022e003808a82ef171431a8b0f087e09348158378824b04940498297024a01c417d82f902ee3fe46e284b307b615ac4c4875b0f121d642418031024a0bec28d81771ff23404099815d0ae50bee14b81771ff236fc25983db02ee0bec0ed89890eb638147fc814d1882340217dc4b307b605dc092856b05f60a5c02584dd0392066c7fc827313121d743ad874f1c0a36fc8b48dc5030e465c7d58d7485f712cc1ed856b02ee049414b8ff91b7e26243ad8e050eba1d3c139819b1ff205342c98dc5030e0bec6ba459393121d6c7028b57198515ae0ed817689670fa40bb44919bea3a321edc1771ff2049404b8d3086a7050467041db9ff2361a0bbc125175a05dc0ed8dac82ef353c0928c61005e36a404b8d251a9a05343ad8e0502ee310467b417798c2360401782731b52025c6928d4d0eb638143ae874f029a05dc6d581871ada0bee75481cb052a12420bbc02f1b52025c6928d4d0eb638148b4416f87c20f6a092c12502de285c2b5806f007248cc17c800d02ee31f46a984b31a8905de2b5816f024a285c7fc8d0100de0be401c9233001a32446e28d8704e2089c6ba416f824a3fe46df81250b8a0d4c03784431ade130401c85931ff205bc6488d8702ee1654680815b0a7e3b4c806880119861e3461f9071001905de7fc8d870886067417d800d1b8a053c0bb4595a3fa2c6a0bbc1650a7605dc3c28eb321d50d4e0928ff91b7e0d4c2c981251ff205bc6aa8c6d1a0218cc01b919f1a990d4e0928ff91b7e164c0928ff9089e01442e88d5517862f1c6368037029a35343ac875b09063814236853f1da6102427e84c7098a158c2ae87cf1d1a214c1a9825519850d4e36a82e108de03e41a94593824a05bc280cff91a61047e3c287830ef21d8408f44dd807610f212ac03b1bea10f2092c16f1b5a321c04e806f04aa0be46b68c871b56112469281651b0200e4919800d1a9e09c414c8125011233dc3b280e50f1232ec0a3908284ab3604221806f1a4a2ec45d685c51b52164c2298255049a33dc26e853f08da04dc28091611ada096c14487f7053245b400645939b02164c0ce800c8b2736a46928dab0a7605940a790710f0a3acc6d490eb1b5515ce1bc85571f190eee1dd82c68ad705bc04e427d8a7e03e419e41af87ce06ba0cec03923f905be04c819d02de285c13e90fd07d215ac63e8d4519be354c23c816b08923c2480387550e9e1d8474b90ab1a7d15ae87e8a171ff2361c6488d011b8a09cc224816b1312401c3aa874f0ec23a5c8558d7487d33fe4636427d833a05bc50b8ff918da3554006827d1922340409f8fe70eaa3a5c6e282f9106e386414583e91ae905be2b5819d1ff214ac6368d551ff2361c5e28dbf1b8a09cc23684c30a722d448288cc3028205bc680456b801a06747fc844f00a2171431b8b0f18da35545e28dbf04fa055c2368f090eb6381477e864921d6371478c848b1a023a242648f35174d15a66758d910aa3050482687ea82df00ec080907d1f3243e40578f6902e605bc1758a13228a12867258322833b17142a88dad0c6a36046438c6109363c243ae87550e9e1d842b490fd094236ac67b8449033a3a5a2b4c28b243d15466d685511a9d154e14585f88aa331846c082731e121d6c702802f1b5215440068c611b0209cc23684310aae3c243ad8e050eaa1d843ae874f190e14ac3788dab1bd243ac2248b511ada067465d81cb05324644128455182ae43ac6d586350b8a3c6490b8cf7052a06346b6454f869a3bc22a5ccb718f114d6018818c8a6735c48bf8d728a5718dc378885c8a4713240a090548a3710fc26d830e8a2b00f408090f920fa05cc76f4513805e00b4656451182863062280c385101e3cba27cc43f05fe1a2c37a850a89e731fc278c53d1d95134e3b281470f12420a259c4350966337a25bc289215912ce1138d3e8963059454744ad827204fc64e449b84b609dc24d436f887e17dc1b7850289533be40ed44a5887e0c3c26c83790c6e15a42b88896894310fc37d840306de17da24ec26b1abd)) (q (ReplayFast.packedGroup 6 0x3cc092803d00a23a1c22782b50bd2110c212844f024a171404e81ef0e22419c2438e4b031614b2079c12500222fe401e80510bde0a1411e82e902e20ed200ac01101e600541fc8548802b04942b881eb17f21a9c2e2844f0bd203cc52f803d00a23a1c2f78429056a1d0400a8705039e419c19184890aed07ae079812517f2014401e823d02e30d0c03240f3824a2fe401e80511d0e17bc2f48425085215c422782b5002203cc35381710a921d0c43980150e0a1c3423d8025039e419c7c78322837707ec1da4171824a15c407986a70bd217bc3a540f38bde0494008828505d20ed200ac7050e1a419c7be802b016a118c2504011824a078c00a80110aae27ba078c44f00a20ad401e80651dfa07b4078918c802b03cc5fc8051024a00f40088171002a396a0b8c63701e6113c5fc8125002215c42e28a5f05c600f44ff40f38c6e04940088bf900a203cc0fd85c5089e0ad416b803d03e610f426f81710dba419c058802b00e244320b8c2ed03fe0b5c22782b50b8a3b6468f842905ce02c4056906705ea1b1c1af8713094103ce5fc8125002215c40798171024a00f40f84171824a488c2b8844f00a20ad42f4805d02e217ac04e830f042202f2079c01117f204942b881eb20d6272c07982d9017903ce09280f3089e014415a803d0b8a0c8c0dd809d03e304044ff41eb889e014415a8125007a15c40f885f313fe040404e8e8d207e01c4169832d060106f63a582490e85068e75580fa82ef004c8b8417180e6146a093c5950d820d7446989e281db234c72c86248043008c67a40198c9205da008c01900220494911844f0b8a18dc58781a3024e1ba436e8fc302e200f40288063232a08241028e8d1dfa198401085f501d905c609386dd0dd2113c2e28637161e049491180a101362f140e081b500e2015c7858661054e268c102857d0bea1d246b7861d08c21052093c44f0b8a18dc58781250bee10a40de803d00a22b4c74686491dfa039c0938170837b113c050809b038206d402b8f0b0e8e1d2c30e834b0829068e17181bf109202720b8c7470e961c34763412781ce18dc0e090d91d7a0e342ba40198c6e006205cc59f001900660de81a300220494911844f0b8a1ba436e8019007a014411e82370e5a3a3477e80b9182a1dfc093809d02e21c64398872f0c4a39640e341718b8a113c36e8125007a16540288efd046e1ba4587922302e22b4c0f4866109123a2405e417190ca12f44474127847a113c58782d3037619842448dda8173113c0398ad303d500660d1844f0b8a06f400881252446028404d86fd10d6015c40f812701722f1400c833b068202f205cc0710bea02e40f4412783d605c416e812683d7171458786e90dba44c42ca8bd083a71dfc01541a38c6e068a0dec12505762fe20ddc44f07ba3ad20d1c1250bf22fe401e80510b8a17dc7438425085200440de81eb07ea07140dd883b03ea0f140e981a3111107d60dd8051089e07d415d81e90efe3bf215dc051007a01920fad07302520fec1f541eb837a04945fc803d00a217142fb8e87089e0ad404e80231092463403241bd824a17e42e285f7084a2fe402880110652025c5d383bd078a074c0fa87430e961c3475581bd02560d7c60a8e4b055607ac15d82b9944a274415c8a0085770b1415e82bb13910b164e182c513e90ef60088bf90652049401e80510b8a17dc7438425089e0f3460a84df077a003226fceab217e38621e6cba7089e014415a9073079a1d1c3868eab231a0fac09643cda0e6113c0de812b02520d7c2ca83eb1c960d7411e89e2865317e40288125007a027419485c5109204942fc803d00a217dc74384250852113c15a9223079a01447ca903f0efe07a21e6c1811d561654312861f0c8a02342cc83eb0166348a0c0c12b025a06048c683ea817302e418743bd943a2824508837114150ca60fa806485eb137c8d642b58d36450a008c63700210ac61de8f430e85092e0808d7e83ef0f7458782b106ba16520e9c5f70bf210a400b40fb91a60aac31240438e961c147a1401d83ee3bf2008c44f0b8a2c3c092922300220b5c17a801d008602c433087130c4a0f344ab83bc80870494008844f0b8a03ec028801d07ba3ad402181d3221907ae6c68c550ad2320a0e9c1eb03ea00ac21485fa81f700742e2844f07ba3ad404d401d80220b5c0928043089e171458782ed003a074c07d81012045082e288800c83a70bb416b8f7d05ea010c0f5918d03ea03f48c985fb085202b4194859681f70274092801105ae0074176844f0b8a2c3c07d8025015a0c8c7d9918d0b22013a07dc071024a004417682d7089e171458781d2803b004416b812505da026c22785c5161e049400e80ad06463ecc2c88622803b01c40e9401990d600741254011824a010c0088bf90b5a00442e2844f07ba2fe402885aa8023049422785c5161e16d405085b710d6066c00680432446174490d80fb1f3200444d680db0a22006401280b109ca386410583fb0b5217d434182b50cc116de22785c5161e04940219195041203ec8e145b58b6a08dc11e8fb913ba03ce028804301e516d60219195041200940e780d7020a3dfa2d6c101135a009408080db0022014422785c51c9a3bf425983010bee109481945ab9ad602721eec3dd07b218921fdcb0f07f63a2400ecddb003916a650e8a0f1416) (ReplayFast.packedGroup 6 0x2946478d2f1b8e08fc6e4862d054e354c8898236849336140528c8f18d607ac1248dc884a336f412881ef014a09246e48d851b8e18b46c28c8f1b920a7c6978dbd0a9214fc1578af4854f2f646b94251814a323c6e38d85177a2f04635803104f6416c3ae87551d7633a473f88250ec209246e4862d235e0a7c6ff865f024e39bc79986cb0d9e427402380490ab213141e4875684932fdc11fcff91b5508f61f684ab09f508de0068d7307ce09e42df829901060b3489e81590f5633fc3cf854f16a508063a78e7f04f616fc100829923be3bc2108c7631e65083679982038ed2049a100c27b0b7e46e414c919d1d0507fe14d826108463ada0fdc26b148507e60538a9a83ef388c1b341f5887e00c4784825b0bf2347c85c41b7851206dc04f41f3952635ca0f8d13b099e33f20f7c09917ed07ae90a8d72838b02645f541bd954231fa0ddcaa11889064e90a8d3e8303154466f417d85b6357a079c0f31af104967e38d0481e711240e5829904a23db4044834d08ca3412071c09917f101566bf8dac808710fc21b84d909ae419c2fb401588424772008c055024a010c2b3801500e2171431a8011175a02d437483330ada03cc82f870b08ae02840f782410e5e341a02ac011008604942b686350ace2eb400a80b501e6417c1e984570e160fcc2e280e3161e37a42c980550e7a35a468340558e16015422b8ee70e860c8c2d289c5014200f481140f38e1601c42e2854502fa20e494483ee81c7115c15483a6816b010c00a8011175a18d42e28457161e04942b3856d016a297c1e981810dd21b7439b87310cc2038c1fe8c6706820ce410285f501e60c3a0c0c043024a00445d6801520be15b41e986350b8a115c05a8a5f161e071482c8de901c60ff40118d6912820d1481c85490b263aac30d8091014206040c940e3802a025c0dd40b5808618d409280b50376090407187191a0d038e021801500222eb431a85c508ae2c3c0e28125037609042b680970a9200f405a86e90ace1b7433083d31092015482f83f31f5e1d24352902311b611f48bd80fd01c627344d98daa816b04940218567002a115c2e28011175a01c431a8b0f038a01542b690590bee08d421288490376012c04b8241037a152435286a10e8e0c8c3828661016a005c7ca917b01fa07aa00ac043024a417c81080430c6a049400a8d0683db32a48f641e98d86137a0e2c2030951070e0be81c2822344dc08841a39a6e3b220ccc0691059049e0348324803f01cc18b4015803e1cc400f8125008615b431a85c50bee108400a8725037609042dc40fb863e068a00fc01f024a010c2b68378803f010c09286350376090482f85c5003e114c38580fb024e12d404e41278772114c09280430ada18d4642856700222eb435081270e5e1b747009252824f0494021905f0c6a2e9c04e401f824a010c0dd856d0c6a090400f85b8810b36ac2248c86803f010c35086a50c6a04942b681bb04820f4c642856720be00445d685b30b1607a438681270dba198400f9131016e076200fc011024a010c82f856d07a6007c0cc8011008618d4092905f037609042b683d3175a321435285b30b1607a438681270e5e027400f86c90b8a3c243aa875b1c0a021421684c107ba071c0808c15038a183427d40858022010c31a812520be06ec120856d07a62eb464286a50b66162c0f4870d0632124c093809d1c3e007c2b386a10dba1984042810103d70f1423d83eb08cd021678487550ec200440218125048200f431a85c500ca07ac02282950c4a0f7c2228159010a321a0f4c241007a408c083809c824f17140218635024a15b41e981bb0d4a17dc21081271bd21a84008905f003e0904642803d0ace2eb47d780fb0e8e1b1c14a85490cc207a40e081eb0333066462d41eb9e121d543b08065008a321c3e18daa83d302dc0fb41c59b6633e474b8c88833331945ff8c430332313a0ddc01117dd068e18d82ab0401049e0d184df0632049a0ccc227182d01861f589ac803f003400f8c4f04d63572021c0111b59007e12f82771885004609285c5089e004478786350b123934030801f062638ac155401f8c6a113c2e285891c9a2324587856d1e1e488c38e87190e3e186c021823f041a122400f406180223fe45a38011089e1624464870b002218d42e281250ada17dc2149059089e16244648e4d161e488c382856b0b12113c02b8055082a0d7c0f485b10d4a1a8419184890cc100460088a1717f2066417c8071038a1bec0dd8b9b01a62ddc0308b910a6a00320e2c01103320be4038806f013a004421f887d033304945fc803d0022285c0dd831506220c4c5cd82d315a62efc5bb8b5f00c206641558898837700443778011024a06ec252921f050e02720ddc1bb089e2fe402882b5024a004421f922306f215c420d8a668377004437781bb00de01c404e801117f218dc0928379243e07e401e85470e8e1c3407841bb889e2fe402882b5024a004421f85c51ade136426b906706f1005652f80fa80230494008801507a505c62588fad18f503ce230845d0d210056092801500220a1481640f1889e014415a8649020e019200ac1250ae2113c5fc8051056a00f400885c5085210942f485ef1d0e00540b881bb0aea1c2c46980f30d4e06f452f89c101e106ee14281c50376014401e886082e32fe400a80110a56))) (q (q (ReplayFast.packedGroup 6 0xccc1f381350236337c14f85611a0a0c3c5364333889201a46878cd50ac2133c20c8a6d1a6a0c3e7fc811285b7112467b84cf05b502ce50c803908920294072830f01661e640c783a91ff235fc11583330c5a331c6ac803508e2158478991a31af10cce0ac82dd06660e5a1d4c039160602940728441051a1bcc87b8cbb08d200d46a78d6d073715848d18f12816302c40b28a6506670a6414f8d788163343c65380b11a690c6e2de87de8167286471180b701662d4c18780391606029407291f708820a343798357073643dc558847f0d421a1c181430f814a286407291e71aaa330c01b90ef061e1f8a174d1e714da059469842c99d0236848c981968427337c267833280ff0b240528bdd00be0c6c16480a503de0ba422082130082444c03f800d04b60de45f4822717c50de6220854709b6367416a86eb03b202bc870421388821124034854717ce09d45f7821317fa18b42de8da508d21f7a109c54704250d762c385ae85d307bc16482e917b50c6e1648bf882cf059c409800923350b26164805f0a8e02640f7831b007a09041bc83a71ff235fc6388101037e18b466983a9001a09e4148835c874f02646304379814a09ec01880790eba1d5473f88250ec20eac31683791ff20e9c64a43ab84f6090401e8547013202941bc8d7f06ba04040df8cd305220ea688b8e1d08fe405c26b84210a990e9e22482a1171e2e4c0238d7886f3321c224832d854235b218dc2c9013202940f7832d1ff20de46008c3918e201a42248e9f196a204c3b087f306350e3628b8e6e86f30b241968ff900be026412480a503de00c403c87550eb2120c1bc800d071a18b464a8d59208a3c4c682846921f243bc663438d80be026405282c9065a3fe4018824900f20de4149854706b90de63ac84830eba20942a391170de60fe423487471e261bfc6ac8e6f18f90d7657184b9093e12ac4c98ae11c3a2b62196c05f013207bc63080a5190e00c404c824900f21d64241835d065a445a1aec031049201e43ac84830eaa00348228d4f19ee3c4c877846921f232ea196c4691e26353a164c2c9064b029464842c983de02641928c6c80bf017c6e080a500be07bc6498449065a34cc29d816506f20d7418b80890eca1e24403907105920034242809f2116108480b8dae86f307bc02f832d252202946498449098636bc6ab8d77154209461288dce86bb34cc0528c9318de11b462e432d80be412c02f8c6f014a324c5fd83019aee4854171cdcf05b336bc128cff91b95017e128805f17e90946052805f17ba07bc02f8be90892130c2df82630532094c00489d2824b0abc57740b18b7a11c43ef405f814a02c40f782e300be323422480991a5a0594128812505b200341418d7104c60a645318ac51cb20f6440d42d984a234b413c8300824b029464680991a5a36fc7fc8dc3024a39ec92f42518c5a36fc7fc8dc280bf0b8c05280b103de0264128832d001a017c16c862d06950b6663d853b050631fc131854915c5017e196800d0506130c1ae8ff908920abc02f816504060b646bc405f9a26017c69a435d8892130c698816505b235d2196c32d18f61ff43ff8ce922d60d2e64a83419ff23242196c4c300d211241828da30643140469a4251864232447fc8c950c5a111c12843218132130c034844906423fe419683339a1e3564101c20324bd0cb674f82d71af10c8626182ed88920bb218fd0171d1a37d419042ed9aaa0b5c6ba42e39b52029405881ef0986021464380991a4a059416dcd6d05b3161414c876301110b5e2b0803705d90af63a583d10e8109462618c7d0ac20b6a0ccc2e30fc502c60588c61016236a40f7827b1e1202c405280671d7606642df8d6c8333130c04287f0816348d40f782bd014a02c47fc80dd18723004634923d18e1037605282491e121d743aa87590eb633a42418e05024a130c06e82510892066423682d8824b354465a8dc281bb130c128844903323f1c2768d591a0a0c7c78990ff198d02c663681ef246a0af40528a191b7e479c1248f090eba33a46f1843108d21d5402884c305ae00ec08090f900ca02c409282508163192477e8247061a0cec06e80b1091d0b5e12491e70fda0b5a15ed23503de00f41968ff9048235fc0528a190202070423d82bd18d231c415585390c5a2c5a15ec27b1e121d743aa88250ec20af415d844706360662196c1ef014a31b4194cc91064b11241508d74863f054c75284730ba50c6e73785171e6505be364816e862f0a646bb431586ea00b47a387848627098484840df86be44e406f43119b5233dc20f8d6c804f151c3798026861f07946ba430582ca4552180cc8d046e35c217ccb51198502f61d580bc85eb051c4c042ed80da16fc0f287be85d311241508be885cf16fc0e5829904a50b8e0f28c7e85bb096c34642db8dc631fa16bcc7705ae32ba16ccd352282370a16bc44905410b162998cae84a3019c63e8c9504a2262215ecdc322fe331a15dcc7722fe3232155cc6908de302a154c27b04c631120eac31d03a90a9e384874884a3111c3e6424984ea09ec61c423f82b645ba11bc3e70b7e0a641d48eeb001217643d54213889e1624324840d137a10e4247845b1b2d07be6e2823703de0922023c27b0c5a16f414f844b0cbe04f46ff8e6f1e664274307821320ca011c1e48304846f2fdc12882491b0a) (ReplayFast.packedGroup 6 0x1d546f5875d0e9e3fe405a8f191b7e34043ec8159173235d20fac1f507f22e9c3798da883eb08f4006827b03ea01ea11ec00d1e3212b4105803b078107d63aa8deb0eba1d3c78c8da919ee1f640ac8b991ad907a605a870b0a8a07d47fc81e907f212d45d389a112ae1bb42be8dcb04f611b421885571f2a479a0f4c0b503ea3fe40288f190e1615141a38453001a09dc11e8bcb1a063bf424586491d120a440f48d7713420d3c4eb423d801a1b4413b84e9016a3c6410581f51ff201ec3ad8e051a02132411e41f59b5e3c6413d81f507f22e9c3648cf70992050403d875b1c0a126427d846908de32ec08091bb12f908ee04b8c8683eb09ec2748f19012e00341058c8719ee01ec3ae874f062235b414c8c0883e30a7c31682770ec61d9c69e8e7f203e0e2416641eb992648546bb41bb837636c20dec75d104a33a480f86c90e8e1bfc7378c8683771d74674916b1b5d02d604c80b483270d3c3af4181899e2a82079d2151ad902d60798c51030203cc0548b5516b21f4405a8c6b012e31a429c846d098631c42238c01053e06ec23d8c61032600f410982af03822bb20ddc101007631a4261844718c2084c0c9c1bb187106060798c6c824b11ec09240f3812e03ca0bec2731aa903ce05480b501e62e6c5cf8d8b1b0a05f46c187d11b0d05f66408d871b022d44658803b0202084c0be8d4481e7064c0798181086e3d9a0c0c5470dde34dc7a0849b0aae0dbc218902b08d211c47298b6a81e703cc0c08c8d191e00c40de8c7f04c22dfc15d800d020210aa0dec447191a130c0de8c7c8303060490a8d73007a48546b88b51195e35b40808212830307ac14f921503ea07c40c08d5119fa26246f78f6c830311b429c823b04e6060211dc35320a107d690a8d71242a11b429c8d3f098648540338273131210c482887550aae055c3b090c9001a3ccc2dd86f102b217dc2128e81058903ce05a8c951b8637246d88b51198e00ec08082131ab209cc4c4875d0eaa1d3c3b080f2832702d40c98dcd192207ac14f8547087e1bbc16a8d011eda1d8c77d87dd03e9064e64880b51b9a07ac05a8dcd0326089e90a8d708327064c14f82f90a2a21cc006820b04ee20d468041939b7e0be40c98101007626243aa87611f8e3ccc0ac907d1a0107be11d879d1d120a9c407835d0cc1071615e920e815302a402f8d88815307bc02f8227038a09446c08d8317d6029464080a919ca133c6c38ff91b16049c3b482a51ed902a601c8d15014a32040b28b0304b6361c7fc8d8b015235147c88d5e81533fe401c80a90425094605281ef00be07146c08d1519022fac02881650892130c12882db090a3bf46c542db9902049c137c769054a0222128c165089201a48e48804838b017c0e28226846f1084216854c844f017c5f580a5190231446c08d871ff206666c5818f84de357a0b9ce7f104a1d84023416b84f61aca078c105099502c62518a368153444c04c80e522ca043418487990d4a0d0c5a983d7103e1d0a03fc1010a8e46dc0da80631c460a440bb405f814a017c0f7807f192602c46998165015205ac681929101e2444c00681038a7a040a0b5c0a9014a324c699816508920394662929101e2444c18b800d09a60222078cd57014a02a46498d3302ca00e4581825b1aee3e4417140a9814a324c6998165089231bc73b8d0301e2355c054816b001902a626d8c931a660c5c04487631df635f466280a91d4505ae018816504ee0f9c0a580790eb61e241ca40f198de26243aa8bfb1b5e1d8492f8250816307bc03f805f209602946498c6f006202c468191e302d6112403c90070eaa1d3c3b08e97215635da058d23509b641cc63780a519262f345e58083007a02c40b9918d1aee48546e780f11b5d02c67518e23016e02c4006911714f6009a058ce23014600947518cc5007a00c413b815120121d643b78dcb048211c42188fdb0195020e63780a51926355c4c487550ec2020c0ac8f3305c5020e6ab8c6f0a8e3a8c7118cc50106445c37983f923e633ec8e7408384e60034149815106be269a03fc07f01064a42054cda10fb602a2041c07f00be07bc052808318f602c463c8a19031e444c279800c831f020c0528c7d18fe2f640b8cc95023f0d0464340b38a7a4602058c0a5010631ec50c80e518ee02c463e9113001a31fc1f3853d06ea321c3c58e7f234e0d2a058c0350ac206648774083814a286416e80b122260034041817105b61124059853d0206338411b862d10c63402081c449099e04d408f40b399aa089c6894083a226003401c80e50166020c3cc818f1dde084c69883e70206330a109c2411afd020e00682dd08822d4c1a6821302ca0f9c041862d05ae051c4d789bf073a1e6a16bccc31ff2331a041c3e71372020c0a38cae8427112468985bf053213ac77980090e9e1e7c1298767104202241c68320816703940068d2507ce02cc3cc818f1dde32ec081c14701f2260a059c1651c46028c65d814721061e1c7c040b194320b7405980a502e20b6c0c88449061e003437980b10c5a040c7fc82131a0a35e426782d682070bb42678d00816301440528171032200e403782e91ff20c7c10982af18221584058847714da040c2bd42e982260ba2187c449061e18b419083331ff2341426781350a7a047e08f916e8667044c8f38d01026a26da187c4491372)) (q (ReplayFast.packedGroup 6 0x58614f8dff058e001c1b88f2c82af08b41634125806201f43ad8e0500a2113415a8545179e370c23684c909f637343648e8d081e16342458e890b41043e65b8011012e0b1463c40eb812e094413b803100fa1d543b08deb1b6236a42648c87053e37fc022800701d501fe05a807f18a2151408781571b061354092800d07f21bcc88b8027046e1d1c234867d20661c1c0b08cb11c4a404409c41619b1205846a28a4704fe10c2092c13f02a204920abc1530282049624a8cb0821f02d403f854518a23624058810f09aa04941fc86f3222e009c11b874708d219f481987071bb235140b08e25202e3602092c4d5012e32046c5844b0b7a35246c0844d20660494658802d1abe0a941684125889a2e7c5cd81571b0d043e04b8c811b16112c6c485bd1b06043c6c18cb108de025c6c5847b02330abc15289f6821f32dc9168ce48163076c6c0407f816a025c03f8c6f18021514058810f18e218b42de829f18c2113409284d5206604641fc86f3222e009c3a384690e0e1f7c61c81610716405a08cc4d5089a025c600844b053e16f4316800d0232302c09d8c1902ea3ae45a9411984f2025c6008cb7183205ac1f08069059a046c3d581190fcd05ae0808279217605640b58088824b31c42de8545012e31a409e83f902de0aac092416f812e3004638844b020232dc0e38c1902b20224198876282d71d8c08d8d3d0712176a09ec20b196e02e2058c545012e30046378c6100a211340878c710c5a0a7c09e83f902d613543799117004e40cc3a38a01016242941c5841482d70fe404b8c710b7a1514634816b05563004638829f0c5a04920b5c0971802112c0808cb71832071c1988159042104f604b8c01021e31c4225829f18de16f43168c61089a15140068279027a31a426a903302d6302c23887df18da30e401e821304823a340df90a5057105ae01d8101147a27ac4c38a01095e0a4c25d82b3145a084c527830b08ee1a9a09ec5bd0c5a01448b588130fe6385c307410f87d2318203fc1e900fe373c04b81ea81ef03dc09f81511a0632dc66240f784ee373c6d7844d012e324c07b8dc109aa40cc0878cc5005a01f43ae87550e9e1d846ff80091be1043e13b844d012e324c5e68bcb1e121d543b08f3302b207f49248dca81ef09dc04b8c931b9e01ec3aa87590ec21dbc6ff8001000e03dc662846f0196031417080f51aae00f41098dca81ef373c04b8c9304ee01ec3aa87611bfe001c6f58051053e00ec0808cb71a061324075cf2d04ee01ec3ad8e050eba39fc23684fb06e23b44032407f83d202d42a2809701d6113407b810f191a325426a862d0b7a40cc03f83f90de6445c013874708d219f438387df18fa04f40b087b11c4a40420b0c3f9196e0bbc339413d947a02c424f8e25146d01fe04b800d054e18b404b827b0a8a04f463b807f18f2029c016827b00f61d643b7832508e23764062817f18f901fe914801313d60a4c03f8213064904f60808987097228f2087c0b503d203ac07b844d0a8a043c0b0816f242a04f4115816b027232bc0ddc03b049505ae0dd823b0eba05aa0b7c051089a0ad45e78dc309aa445c01390330cfa103c6e6848b249238920b0c3f901ee113413d854500f61d743ac8ce9104a06ec3b78483037a11346e18d0509aa40cc0b0410f84f60034087813f02a205bc31685bd053e112c0f880870002416c741875d071248ba0b7cd05196e331a087c0eb01ee09ec2a2807b0eba33a473f8825021e18b414f901f1cde05bc166410f80f61d64241876f089a370c26a9033021e34140b0c161198e029c016847121de37340628d5902ff03d40b6c03d042505865e78051089a0ad46e6815782c2405a087c44d02ea2d4c7558ea681ef113404b817f192a055c15d800d07f218b404b8b5d16c209ec2a2850f033601ec3ae87550eb21d6c6748deb0ede407c6f186c90d9e1b2c3a3874b021e31e426480b118ee00b423780a71e423c5480d80cb018a0f0c19584a301ee05b422c87810f6a1f3c2ad82e4816304040e38987147a149c058410f89d232dc8088f77021d05fe0bf8153028208ec162cd05242a338211dccb7198e4854657417f82ae00341fc844d04f6151403d875d19d220940dd817f037b407c2358e6e82ff09ec03d87590ede055c00683f90a8a3414264817f198e00b4237901c82ff2f3c028844d056a04040e3817902fe49246e641bb8e9e209450384e102ea0d342988ef30dfe39bc6bc415784f6055c368807b0eba1d6c6748e0522d606ec68284c908da13ea0ddc27b02ae01ec3ae8ce922d62f3c3ad8e050da2014422682b50a8a13840ba8cb7202240cc2988cc7091611bc14084fb1f3610742ee8e8d0aae068e2c683030e32068a075c097037608ec00680eb190e0fe413d8545037a04e46d486f30e8e1bfc65d8101217605646d8844b1cde209480340eb8a8a43d4270817501d636a411b852c84770b1411d42a7827e054415342c5837a04fc0a88250837b09ec0fa807a837706f40dd42bb82a60504153c54b18ed06f60de81530282094667b8cb7197506f62a2809704f601ec1fc81bd1b6108f613d8f0903eb1d743aa8e7f104a1d846d88bab175e011a0ddc00d02ae09ec0dd807a83d30b640f480b503ea3fe411e83f9174e1bcc6df423d801a02d40f481f51ff202d478c823d027e340211ec27b1e12) (q (ReplayFast.packedGroup 6 0x73409c8471049d01860808060810b00c482d875d0e9e35b41508ef30ae60212029cdaf00a60cb2023c099002a025c023862b188a30e4600920918de18ec6364083885a387480b4047812e020c02780150176011c31d80dc81d7426c3a7888281bb35d46e692151921011e00a80470c7902ee0088ff91aea0a5c05d8dca81070e9c04b8082817700c42b081e51105020e6d6804f002a18e431d80478132043c00a862b1e121d7467480eb0106011c6498c9518fa16f48ae40838132043c784911708d20372023c0510132043c78480150a8e01740068083089a135474c80f7081e40cc05d848b2492011a041c7551bd600540b78083008e02ea041c099198a371c0418160808f1d6424190ef008d05be028803b02021eb40dd8f630b460d7c20940eb81d63c220b0cf5b1a05030622780511dfa3a3406090a71c263b041c540838106371a087c24902fe31ba02ac27b00aa01e206cc84b1aca1d4a064cf69138e0362027c099009d02e600882a5192a004415280b7853235e202ac75d02e61d52027c097009e005402a863b18de0aa400a863b18de18e463080150c5631a42368c710b7a1f7c61c803d18020a7c10981c1020211ec1578c4513ee3fac4fc8813235d0156027801500aa098413d863b1aed015602780150c7601546e080b71919015600a804f0c720154120803d0c5602e4080847b002a18ac01e82410172040407a80311e121d64241846d0812155c07581bf021e3c243ac876f0eba1d3c01e8161192a31dc0648c7e82c30abc78480150c56066c023816102a6288435c89f681d7321c0fa8dae817335fc05c4055809e005402a863b02fd015600a804f0c7218ec02a81251e120376087875909063c4c05d8c7c80ab015400a862b0076040405c8d7f23b63a3423680eb089a037205ccc87047a03aa02acdc11b8632346a885610cbd013e04b8c6d09020154092847b009e05bc00a863d0862155c6e682a5055e27dc1aa828501710156027816f002a18f4018862b020221cc28a800d041609dc03e875d1cfe09dc01e805504560b2c1528161192905be0be801502f2049423d8dad1b7e373478487590ede1d543b0803105f232446618dc51bfe0a7c0b781531f4d05e63158479020200ec6d680511e121d7473f806504560b2c648829f1b99013e01880111b9609ec0278125192202dc82d83290eb21d6c3b78e051b8a330c78c81531a02029c74884f6809f013c6d680150c561454080844f00a200f40088efd1d1a01941158f090eba39fc16783e11b7e05e417789ff01be036c376867d0a8a03020bcc00d04163c243ad8e050eba33a40758281080a177a027c0111b5a05fc0bc8125009e10c20bfc2491a8505e6080803b089e01443248efd00ca3a341238f6f06920cec0bc854501bd05e606084b301b50586784875d1cfe0b2c18982a51af1037612480dd086215846a9413d84ee383403d412588da27a2087c0a50602324a075c0a5192636bc6e582131ff235fc6ab8dcf0456384205dc7550ec21d744128e7f0175011e3aa87610eba209473f8b6916da011c16b40bb970e2e2c14b80471ab101861778060816f09ec5dc8bb51e1236fc3ae87551cfe20943b080471b8602d67fc8da88037103c00d81d2802b026400a407f806e0e6a027d1e71b95005605a807f002a15145cf8b9b1b0211346c3901702c23a3200ac07f016a005402780eb027a1bc42a283f90e8e1c3c3a5801118e2025c600829f16b22d5405d80b718c102ee634847b055e13ba027c0b500fe03ac05a801500fe31a40088c71012e300414f846d18c23f8422680510a8a2d645aa803b020231b480b8d7f0f5a3a3424584871c8616940f786e90579005603f80b501d602ec03f80b5027a1bc42a283f90e8e1c3c3a582171a6e00540278139024a02de226803b0202071c0bc924912ae036c33e89fe809f1bc410b83f90a8a004404b90f502ea32dc01291f308f60abc0838063009e16344ab83b504b60a1401880790eba1d3c6e682a509de451a00ac6f10a8a0fe43a3870f0e96085c69b8011012e043c87a84e102ea41cc01280b723e60abc757810700c6013c80880150b3a41e2092c48d197d043e67b81411b5102ee03f80b5017603ae26a8f668177043c05a80bb00fe03ac23d8011012e049464682271b850496378854507f21d1c387874b1a6e004404b846d023211345e78dcd202e1a94746848b1fd103ae0088db1012e03aa087c0b5017601fc378854507f21d1c00880970202071c0ac85270a52405c7e487550ec236c47998c86817702d403f80bb0a8a003404b810f00a2113415a812516be3a342078c9102c3122c243858702c1049605a8011024a11ec13b829f242a01ec3aa87590ec21dbc6ff8001000e35c405a801108da32bc062816f889a151404b8e8d0972490457684c1206642920b0c58d1d12069c2d0412580a2113415a854504ee2f3c6e18125198e1fb46828dcd0aae13840ba90111d1a40cc298848b0345043e0088db101d703cc64340bb816a003403f8101007602ec008810f01d5055e1f28156821f09dc008803100fa1d743a7810f024a2a4c0b08d7082d71694158416184ee043c018807d0eba1d3c008812515261d6c70287551bd61d8473f8051089a0ad4080803b0a8a025c264829d09f61b24746840f00ca122c115821d02c22d7c74485a11921) (ReplayFast.packedGroup 6 0x6c400692331aae35dc51980f31a0506c61528603055e11040378369086a0f9c0df81b1222a0a340ee8b7719c22dec7c8813b02ca33dc0de8cfe83bb0da40cd815b026a26a446c89f483630da41528603055e066c76a89f511b226a40ad8ce1036232720dfc44b1a7e06fc66f408b889635146c48d5f2466170c0068dfd0f461d3c3bd87670116045c0d88cb08117339452a815b026a022a0ddc2a5007211040cd85d103ba0b740dd9115051a0da40f084db01ca3e941d08ec483c318b40f08be1017a056c67041e18c5a112c5c58b871a7e337c7f5816702b6204c2ac855f041a13448d741bb8c5a112c22081e117162e1c69f8feb02ce204c3d485590abe46bc8da86c91d8a354c0dd820283c318b40e98be108e232ba0eec5bd089635146af83770396394479382530f421b2426084831e2611a48d541db82ca33fa0e6c1cd1922078c889800d1b0e0a7c3018dcb157a3bac3d48feb1ae907366488bf9039a00e4919844100de066c301800d1aaa361c5e48bc5053e36b40ed8cc3027605f40de8d01055e064468481351351076e00680f908e203646ba41cd8c0618f40898d55157a361c6e58dad06360a7c8f380bd00a211c457c815902b6330c0708d0081d303e407441bf8b86048609a8120836303e423880d882df434c04c400982b60df40ee8088800b11c401a80f9028e06c413684090aae00143b180870012001c0b78f04800b1db43cf80051c1503660a382e101b208ba045c08b023906c60a384710fc61f843a787711f02031c0058e0b06e6096204cc0991a5a064e00a8bf4813306fc04c8c2b1a4a2f9463d8d15053e064c88a825b036234bc0728cd509623db43b1879f03b6073468741db9f22344a0d8cb81170a1104037844d037a405c74684870b0e06962a08a9c832700e463d8d15053e110465381a51a5e064c8898213001a267c66a9165021a0c243cc8b5303621aec3cd419388e200e468781d31a6648cc0068d13063e064c2178557041d0696653847100a200e463d8d15053e2e045c2844100de180c22681bd202e3a342dd84870afe076c12091130426344c157800d01ea097c0f08d3307220a1c17881a506a9078614f844b0c5a183c0b3833f1041076e68781d31a6637d421d877f0a820eba0e9c62d06350736889800d02d308cc6894099837e071c0b4809916962d1c3e8416981322fec5ee844b01322d245a28beb0c5a07345f39113001a2fa40b4837917c5073604c8beb0c5a112c03485bd088209d43ef84690a8e36920e3c01517b507063b082a5010d06fe69880e318d906f622684d50499054600a8d14825b020c03040c382a2030a078c051089a0ad4037803d1d3a02bc2708da1030603c205dc283004a48fc05d40c385c200c406380c3080a002c54f40cb85c205540658a0d01460bdc17f812d061245220ddc4cd21cd06d622082d4834f0a0c05d41a3802a02720ccc46f231d03de1c7818701ee2d4a0c9c22f0f1e079a0b3c29902ce1e42022c045082105fe1318abe82fb078c08b417984be170c0874177a2e606aa0b9c4db04c904861a7815b02421d8c5d28009000e45dc12b416fa4721e820b0d05724ad03fe22680fe82770d6488a41019fee150c26a84531d32040454b410f80da133c805410784ce072c79b8f088203110403782690b96150c54e848703c103fe712840e81ef0d347a240f382b63e42074c2e1131d016602c91e481c300fc86d843d043e45e206ec18706a243ca06cc2070f410306270826480c70bbc142913300c63b7c927913106ae1bdc1d940bd996a39ec79940bb85de0e64205406385de06e2012c28300720bbc9128205004a018c06b40b985de272c7408da120d603a419140a9a49611ea04bc62d22d60a7c40e87af1dd5021631c80a88107012c0c3919709ba0cbc85e4061889a3a340288254809f053c29d804e80bb0f2c1e79124809f0594501925e808f04ec54984cf0325005604b8099002a013c31d804680b713240a090190fd5014e12080e0808f011c6288047009e32040238d89002a18e40cc404f9b0e011e04b8047007a013c00a80b90106014c7fc8213055e03fc0e0806100b6166c042805c80a702640298c6081070054027809900a602e4023808318c102e6029809918d9014e04b80528107090401e8213038203fc030859b037602648db8205052210fc2f6887d0a0e020c2844085887e02e2030c0511d1a104c1c08d1a80a700c4023804f002a014c157806118fe325413082a5010a18ec00a8031055e31fc1308c95054a0214643805b00b9021631e85470dde10fc16a8c79031a003414288730f622762030c053055e011c027801500c2021402d863b00b902e614286fb0f95017601e8213037e07040da82410376014404c801500ba02e411b9117056a405c0838e1d09aa40ca05cc291236e08140bb80bd0b4e388c7558e1f0e890216028801500ba18f4377843f017202140068285046e153415a8242810b005431e86ef087e151c16a80311aea48540c68d0480c3014c0798db080a7014c7fc8c91009e00440298ff90a8e018488b83f90de60302030c015013218ac06c800d1b963c243ae82011ae9014e64380110062011c00a862b1b5e416c3ae8ce91b5a0904029808500c21e446b6406186d200c482d875d0eb21dbc3a78e7f04f6155c0308d6d05320c4c7828cbb0016))))) (q (q (q (ReplayFast.packedGroup 6 0x20404f819d001a053c7ef404188da14fc0208005045a110c3018081055e2e6c02784e908f611b429f804519620a946af8beb173e03e4576819d0a92003406c8d45050e361c0b08d80809f00143018081045a30fc0278061055e04146c1829f0102003467e83e703b9041603a8081042501863018081055e11b429f84e9009e00141168c3f008a112c0348b1b001a0a9402083e704222de45ba8ce10b86097c77f89f5098e131446c89a902c6057c03081e3037d01862e180370396426c0cc874f1c1210243b387a90ac615746ff815710121d32020c44b1abe0104672404f800a08b40228603010205f42aa81e304b60abc04f82a5009235c46a88f911b52059403040498a7e05f461f8443001a053c4fd85491d3a148410b40418b86063a002c0450896180c0408005053e01240208075009e13a40459113001a041415783e7198a00240f08d02820b444c006844b0102445412d8d770b86048468180bd803e0392027c0491b8201240278cc908f6001414f860301020abc4fb81491989013e0248dc100820124002853f08da084405e81051a06013c087c3830019013e14f86030102013c0a78dc709c20abc05489f6820b001429f846d04220124681844b1aae35dc5198097812e3e4206bcc671282035a05ec04917f5025e1128aa0809b35f454d8755000e48c2024c0050102010403a804d09d2022c889800d0c5a16f414f844b07ce09e4775811b0f561ea40b281631a7a1d843f985db1bc637fc1028e6f0ab201243478eb10b01021e040809e809b0104002804d012e11ec14f8603010204940e98d51010e003414182af02fe35c204bc04d008200140228081013e025c6a880bd02b605946d4806119f9025e316844b010e0034012855702ce35c2043c62d053e3bac3d48feb1ae1013602080050b7a0114225853f08da063c02681d3010e11ec002846d03a6025c020829f0c060204006810505060abc55f89f704c60524657410588da0a7c3018081195a05247ef4087812e0204006809f010e069c84582832416009450984250aae02e410640879aa607a466f823102b20d347998d3f0ec61e7c779404d8986080a020c045143100166c48087009a041427480750102022c889800d008207342de844b17d632c412082a5000a357a082c04d033e11ec30180811b0632c40a48118809b16f4043807508960204087804d09d2022c88a911304b6003400f8d5f0242339200fc4412226135474e80af003e076429081b4809b021c08785bd1ce22e6c2258beb173e360c29f846d031e339474e84e10312060c0268d451e261f8c3a78e511abd013605780a9020a06e45518323009a073c10d410f8b7a01d4022844b0102043c2de844b00d202046c28d8302ca130c13787f0821f13a4220808b222a0394845825b001a361467282a5021e357a116c0451f050006237814901f23d7c000822684570dd43c381fa844f03e47c5421da1ca0acc18c83090219085e61f80c0827b05341f38277027a427c3ae875b1cfe1e241dd42138c42022a108c15b22c22e8c799420d889616f43168167031e33820edc15b03b501860308dbc841705141db420788e210c2100cf3d0c9e3b6a0f5cd7119c214fc90e8e0722c107a666f8e9d1aa506663f187e10e9e3814705825906f613f20c7cf1722c105d60cc8e8b0c0101160f48044824f3ca46fd40559aa6426c6b94045802a01545ed81e3024e011400a8bf709862fac225817517cd049e040819b03d2026202ac055002a063c5fd8081033601d404c804517ee14e4261846d00d216f409384f50f4e1b24368800d17d60fe414183b1069a3bcc5f4418f802a01545fd8081033601d404c846d008a2fdc26181eb17cd015600a805517b5021e0c78c50808b0114040819b040201d404c8015089607f4043800d0512078c7348be721ea2f8c264817595422fa2043c0810336080403a809903fa00542258175196e021c5f141758102066c1008075013207f414f846d09d20054301847b17be05547ef408784322fa2022c0810336080403a809908da0054225806903fa0a7c5fd85bd0c5a074c5f38175001a422c2108207196e2f8c26483311dba1d8c5f7857f008a021a103c0150102066c1008075013211b40e98be702ea0034141829f09d2180c23d8be9055e05fa0bac0810336080403a8099002a112c034916b1b46204c40c84c109921fcc7028be31cde05d474086ff17be081c2268bee840f1b442378155033213ec29b84c1099214c40ba8be2840b16f4882420183d2071a02ac03100a907f600a8bea831f063c6c440f19fba03c20fdc15506690216008808482af09c40ab413f827e07ea0fac54703e905f661f817c83eb18ec1cf41f1a01e3f2c3fb41ef8c0205541368813102e38243b791e883d7112c03485bd03d501565f58b49168a01545fd41eb8fd23c4a0f4c01517d648545f441e7a42a344a0d8c19b001a079c0dd814705c20f9c0d88a0a837700340f382f4811702640b7808b0375079e22082ff0d0a1a2c87b41bb8336027a079c0f917bd022e0e68039088201bc30182af054a06ec04580f31606096c0f3800d2466355c6bb8f9102b205946d78b531b8e11341ad81bd1d1a161c2e741e784b611041b483e7022e0a340f08cad195e3e440b2914d198107860cd80f9028e25fc4fa81b1a2ca33d2079c2a50116) (ReplayFast.packedGroup 6 0xbc0268005011631c2026cf83005e00040028081009a05f46bc8dc31b160abc14c8048809b00bc06080011f0600bc0ce804d000a331c6e18d8b001a049407c81490a7e0dd43c2876d0fba07ec06385831ab20b7c2ab8dcd050e3c02026c0011f06067401780b5001a0f9c02f403f89b601cc126864f021100be0088000803f0a640ee40198a7e0072000c001009e00146e7801f005e370c026853f001a0c140448dc9198e01fc00c803f015e01743d2407f9b9e00343688fd918e100be00f8001009e0014040802f001a008c7c1844100fe00fc88a80871a0a236402d8dc909aa150476285050e3e3a9c297844d1cbd021e26d80af1b42035a03fc0050002373c027802f001a007c1f08cc7010e341402fc005198e0204157807e803f00140008dcf009e017c00683e7003e370c29f814f060a1b446e48a270112331c054801980323412054c4e10cb902260a7853f01f211bc073401f9f061104027805f001a0f9c0028001003e34140ad813500b637242a089af10ee0d8c8d88d78810f001409a815b07ce03e40d58785148a35e200fcf8300be020404380e5003e045a043c0050002013c02f800d07ce020466380f9028e260c10e807f816e078202fc02f009b00040028dc3009a341413e8cc700be04dc264815b1b9e14fc043846d1da637343fd80bb09063c4c6ac405f800a000429f801d18e1013600280011b9e370c0278f831af201346e4805f17fa36c40788d5908da01fa02fc0050002013c6e18d79053202041578cc7029211bc23d89f6805f00bc37980050002373c0278081013a444c6ac850708d2017a017c001000a02246828dcf009e02042a08dc9013a027c889868d1ab2096c0178d7881131bcc04080890a8206d404e408981020224072809c811300140008dc91b9e013c663800508e222fc63891131ab2017e03f8d7880b7056c081404d8532059422484c3011216143b1402f8892133c173401d88da016a00bc02f00f900060408001013d002603f8be88003005c000804f0102002404e801d1ff236bc02f800d009a14fc00c8cf680bf3fe4026853f0152056c02f80bb826e069c120846922b2458407a81ac81533fe467b405f826e11b462087fb24b2353a00ec04f0012005c0008dcb00be0074006405f9b96013c040809d1b7e017c68081370176044c6aa91e704ea279a02fc2831a0204dc6aa8d7523ce310401b81e50ffd00766df853f1a0200661f687f9047d00260008081003a3e0c68880091d3a114c38586390032109c076405191a6396200cc6390e163a740c184e11b4202bc039803b01623ffc07d8323064e1902004cd111b5a02bc02880f109ba006421384e11bea18a410f80088033114c02882b509c2368474e80af01623ffc00c401d802e0004040805f00a2137400e8e810592368492780a903aa065a00ec051015e00ec271801d0191005e040809f1f06110400b805f09aa085202fc0851b59005e7c1844100024454037803b1fba113c02882b5002e13541c282691186172c7d091ab0cc21a043738685051a460c06d401780023e0c027805f007603f466d80811fba113c02882b501a606440ed8ff908824454037810501be0d7c2478017061a0c7491b4105889e0ad420a90270c2a35bc20d847701b6255c1798c0f05f503f6028844f088201bc07e8e8d1dfa185424784d71add034e220806f22a2039444980b109c20d6c46140cb8a7a14fc6de40099cb2433c0974001801200045ef4009819600060438f83009e00240008ff91b5e3fe423d8471006a03e46d4853f0292039c0068d6d04c60a6406c80d321de0a5a000c009009e11ec23880f9010200042298dad0c9236fc028840f0a7e052419e84871a0228a46ba86d90532400486789f681cf0f9c77240d985062782069c7e30fc21d3c3b88f0500162a62000cdbf00023712004c0d31ff23e0c02780851ada0a6406c8cf702b604c41be800919da1daa06cc541152e3672069cf8301b201bc22082690b96114c03a8dad01a62f24028840f090e069206cc471006a02046d68dc5089e0144113840f02620d7c6808d1d1cba388a065ccc31ff232ea060c00517f902d60028d8a8163114c0604099882e21446634097996207e4672408b998e07e4682404f800a013c5f54069a39a04ba027c0b11b15013605a8dbe808b32b40e58cae800f04cc66f4005808a001404080070132079c68a40078c060204157822d009a001c2748005008a112c68a82a508f6078c027406185be4832027cca7006a11bc6898d0f04ba426c5508abf0f42130426482890ede3354065800c809b180c04082af045a001c2748005008a329c68a82a51a66344c237862d04c6013423d8abf006a0a0c00681ef097205d2026cd151a2634cc5ec8d0e8083039c75e4007845a001c002804508962f946898041187e003412f821919aa078c04b8d0e8083344c5c28b81089601a469981df0c5a4824687804119aa132420f86e3001a155c012404189d2043c8b58da3102613047048386800f00140228d14800b013403a8007053e010402780050c06020403082af08f632fc0928bf5033a00340a389f6809b001c020808102de013490a804f195d001e02080071b060186020808102de00140f1808a800f013c2258081196235f454d8755000e0702020c22d00820a7c02784e908f611b400280450c06)) (q (ReplayFast.packedGroup 6 0x12c5dd8dc3176e01c43788d71053609843818ffb228e07241a6828505de00ac1d6906f015a281200ccc691a5a33f40998d831f921d743a7805b001900266a88f3b1ae1000e02680a50012000c65880190126314468a8149173e2e6c6c5847b00be33946af85c303e2361427091011f92105c6c38d810eba209403f401980123454001810b196203e40a4846f08f62612001c0091b16000c68a8c3f18a20534033846d003233947bd8d85088e2fb42e18d5e8013014c02e801d0006021c0498c710126302c02f8c1902923114044818709c231b4605805f1832026c84d8c39050a0024094409b9816017c60c80350f421dbc54c80a3025102266058c4503e231aa043c12508f6042c0798bf90de218ec11a899d010e26441448bda810f0b0c16082b7132e262c122899480bf05241be87751881014e0c2804b00ba053429f801d0006440420e84c30992017c0298cc71af234148018a9b04c20e3c3ae800b052a3c92029c01d00ba021c0a68fc90eba330c6ba874f1536098402940878006021c142856d0da5021e001801d00ba14fc0a691010986061402f80cf0992130420e8417010611ec28980770eba209403d807f010b35b479d8d4e80ff012c1c78fcd052a061c82b911f0afe16342c3860f0c26472c15691790c561bfc184812f021a05ac19b407b810e338202fc47b0a9237246b982611e7604946a9828515a9017602f801d194e34d432881531e3645fc3aa8d2f17ca34c46928deb08aa070c80b911f217a122c2c68d13055a3cec1848d0f021a05b200ec00300f601fc61f801d18e20174177920d18d90176622846d009614fc61c909b0f4638148b08c611832095488f401d8a7e053402e803108da00740938d051ef6372202ec083007601c40258e8500ba0bbc031920d010901760a6853f08f2427c3ae875b0e9e3814018846d003a43ac02a8f7b00ba021e79d8cde810b14fc00e8d00810732a45d8407f800630fc050407b800634d45f28c3f18562e045c28651006211b403d852319aa3dec69784470986344c0318aa11a1d01ee2368c3f1856194429c8d2f1ef633540a091750aae34c436982851a2601ce79d8d0e80070294001807318a2024c5f58073800601cc03d807f012600341f3814f181611bc07c847b010326140108a2080ff2fbc02b807300f6042c29f80f3001a053c1f381b30f0a3acc09290eb188211ec5fb8be31336265c1c78195239501ee03d809300f6003403983e70a7e000c6388c450536097c6368c6108a231145ac8c71007601c40258e85001a053c80b911f0f5a163403f808d239645e4040816d01ea06cc3c18fcb22da31ac8008c1881030a2c4ef407f9e1607b40c580ef0a9249ec511407b97fa01cc001800d17b62fbc03d825f17d101ee02b8be90b860a6c03d8049011a038203dcbe9029e2f8c77184c902463102039c00300bf30ac0498be48007017c0018d15196200b429f8d7d16a2406c3ac8d8509921dbc06e8ce48007003413b805f229601ec3ad87890006349429f83751975000e006914b04ee01ec3ad8e050f12017c23d80030a7e0f9c1ba907102b204947478c411e1628a451084c1193a06548bc812a8007017c006914b04ee01ec3ad8e050eaa37ac65390eb1a6234bc88f81c30b1a3c2c8bc90010005017e006914b00be2fac68a8d811abe09ac03d87550a7e362c7e5801d1b0a04b467240039a6a33540018d1280bf003402f8d251b622fbc6b6853f009600ec14d813c80bf452c13b803100fa1d6c70290eb00ea01c402b911f0142480c01d805f09ba37d411083e3010607b469780cb052a04f202fc277229600c403e875b1c0a11b402e805f1a0a310469a405f85362a5466a853f027901760f58d12809b01340c9404f8e9e370c6b8829b228e0bbc027404d809a0292027c29b0c5a33a473f874f1bc60b2c381855710b10136026801517fa013c02e81fd10e60a1400a847b17be11bc0a98be904c2278202ec1fd002a2f9c0758be880b72a4c6b8405380161c0a027c095009e071a028c76d0f3e3f4c062404f802a2fd400a8bfd001a00540278beb17be09dc8bf8bf7001a005404a8bef17f2447c8ea858d17d245e454a8a0717c5013e00a8bef002a2fac04a800d08a22fa40018be30a4a0f6a001c29b205e000c0c6404d802a02545ed40098ada014a002d0130341000600080c1002200145fd8001802a0002002c001009e00540268be7168e016c002805107462fd4236800880a300545ef847100110136000804f002a2d1c02d800502022fd4236804d001a09e43688051196e2f8c264814309f61fdc5f4829922d9014600a8b4702022fd400686d108da2f7c0aa8f1917c6132427d87f71bd63b8c78a404d8002001402d808121161094213804d08a618e4385883b00a2485a02dc085009b00140718000805f00545fb40058002020400a809a800300140008d35000232945f2401f80e6136c126400180b6000402e8c3f005e01340028081016a34140068d79055e0f9c00f405b80b600bc0268001000a3414638815b02663f243ae87550eb61d3c6f58e051882370c21f8d79027e003437d8ec480b70004026805d005e001402f8c3f000a34146e4800d00b6362a02fcc711a0a39dc6e4405d805e0134000805d000a331c682815b06fa04c40538bfd0ed600e46f591fd023a00341a78d7880bb) (ReplayFast.packedGroup 6 0x444c050400783360282001c0330006001600880a4800300045ee4003800e01746228003005a001c02e8033002a00140068cd704ee029400c81d7195e0a2c4f0802503ae276c27c91891eba44ba012c473009d00660168005001a000c019801519ae001c0258d13195e34fc6ba83e7007a09042388a2100420192002c007002a344c019801500aa000c0278019005a001c02580050eb21d6c3b78e0519c232bc5ab8d73030e0e3c27091a10256004c0518357004a0d846fb40558066029400c80070806338200cc003000e015400c90410eaa37ac6578fbd1ae501ae26a912a803300546894003800201ac003805d0066005400180a51a2635e46228ce1026626646b98447003101ae000803300060424052402d9abe001e02e803300c6001c0a88c511b16029401885c300d63614223806d0806339409988271e621d54658807d005a27f2036c033000e01ac6c28d8b0b8601746288031014a0544031800d04d6052c03e875d0eaa1d643ad874f104e1dbc3c48ce5021232c429e8f8101f211c400580c704ae0dac716406b80c600cc4cc80a480ab018c26a803322560292020c00b1535001e01980a500c6001c26d806b04c200cc00a804b087e1bbc08484030a06003466b853700aa01b4653847122ea155c6988d25048218ec228840f02da01042dc406d802a015413083e7062a331c14d803d04c200cc025842303fe1e143d583ba80ab0984289807300fa1d6c3c48375195a002679d8cc6800f01ac031801500ee1bbc4cc800900da001c6ac804d1b91001e1308f090eba1d3c02a909b000d01b669a8d0f19aa34bc2238180801301ac03b826100c600540048d3519aa34bc2e1829b088e05e4147800d005a329a004c06b00ee018c0368d05011604cc016800880db0984784875d0e9e1d54018843f00da170c14d870300162a6c03f8cff088e1ef4260850a80ff170c0c68827001a00b46604077814a00ca02acfc90eba1d3c3aa85c300f6209c02a407380e634d2035c06300ba31b401980a5087e2d645aa86ef0c7620aa031c001000501760498032807300e46158139194d00e601c8c190262302a01cc13902663272019c015013a00046488001006600e402e8c948067000400a806b191a018c0198c7900fe324c63e844118f6320403b80e5112602c423481d3192901de000807718f901fe0008c7d18f632040db817d00ef31dc07c81b080670004019800d007205c202ec00100b900e6000806b191a018c01c92331926320463f8bd918f900ce000806300d6323400a8c7b18fe000409a8c8118fa09c41f38369022a0d3c03b8c7701f200cc17080a70f920e4a03bc001222a0a340088c95055e0a944fa883113e5018e000806b191a110400a8c7b19022d7c889800d00ee078c6498c7f017a31e42788c8f0a823b141bf86c900c6325203bc001002a31ec0358c8d2226003463b80f9028e01dc238803500fe32541528c7f0866170c02887ab0102324c143856d11650206000801518f648ac640407f8002047a03bc001192101ae0008c91000213a402e800280c7000463f8c810c5a005463d83e704f246bc40e87af234d017e0a58f0680bb3fe4643404f809e370a01bc031006e30e202cc03700c6458c29b86fb087e00543ad87890eba1d3c008805900be01740a8909b1a25017602e80f91536028c033cf851c45016626d8db108a2016480b405d80020044001843f028a47dc02f8c95198e2f4c02e406380f226241338d5e80bf47dc21f805f0b86041c14d82a519622e7c02e405f800247dc21f8c7f172a32bc02ecf4d007d0136008805d0266341467289890eba1d3c026405d80220174682807b19c9017600080370022057400c8e63088a111c75680990146325402b803b00e21244015405b8002014c0528bdc80a700040088002809f00043018002809b426c670404984ee1272016c43f08021bec2864025805a054c7a4401d802a2ff200cc53d1f9238ec3aa87ef094e1472004c015001a3f243ae875b0e9e1e2400480b303e63722004c1691a69000e00480031902323464a846d003231dc23d801d18f614fc0a4809f004a324c0e9804918fa003406c826318fd009663b8c81192a0674006802518fa0a1c15282af08662afa012c53f045500660018c8d08da00246408b5f16c6325400e8c7b0a7e006463c80251926074c63e8049001a422c1419291084a02e2024d18b1d1645aa012c2a5055e012200cc003190e000c6468c950012007463d853f08da45843ff8ce9026e13245ee806b190200646498cb50b7a45ac63e8eff001a32440128445034e405c2b791448033323463d853f08da45843ff874f1902325461f8018803b00545ee4019801a2a4c63f40098006068c5ee4003809a000c004809317e9002605280a10032370c6968cbf01f231a41058d8308f604947e487590ede36fc06382df003a4834004401d801a0f9c0404019814a2fd400c8dc31b0631a45dd8bb7003a018c6a880eb1ae100766348031009613740e48d83001a452c13b80770eba1d3c3818d708033360c6968c6919fa2fd401d80191b8209ec80a875d009e31a46968d8319fa370480a875b0f121d7473f827b1b8618b4099800d1dd60a5400e81af2302056485e8dbc803b0f9c02580cb217a05640d481aa80332fd46968c6919fa04cc6c18dc300323f243ae874f0076))) (q (q (ReplayFast.packedGroup 6 0x444c37d8013001e006400d806b2342009200cc42d085e448c00c858e8037014c00682891606003c009802d0886024c37d911320ee30fc008801b003e454c8b18d1d1c46171c1eb851f00521784343857900560fdc79185191bf22fba015c6fb222630fc14483b5074a1d0a014c00d0da62fe200dc00d0df6006c2f18025804a0ecc1d8868b06720bf2012d0c106ce0f54048401b801a1bec2c74019849a023c0944017806a3852005c007006600140058007006600240068063003202948b18537002e051407c8fc915361d6c051878900cd005e00c8063000e00cc0058031002e000c0258cb1198e27c465780790b860a6c3ae8107198632ec3a78cad207e03dc03440198336002c03a80170072001c01980710096029400d8fc901161d743a78019197627c4657903f0e061dfc0e48045007a00aa00dc00b002e025a00ccfc90eb21dbc003800308d2002400680f906fa031c03d80611a01002e0038033012631840038033014a002c03180170096000c004800d08a23a3481f8e2508b63114345801909b6458c36c8091005204aa00cc007006611440528c7118a2302c038804b0012003460c837d0ee61d3c84d8c39007a483400d4017800e00cc004800d002e0014019804b00e200ec742800308d2018c049847708ea2d646288c71014a3d9400c80371872311484d87a1090631b4151820e80331bec14282ef0222006439f83b4802f001c004800d002e096c01d80330096000c052801100c61bec01282ef076a020c088873f0031009612d8025173e09cc5c640258022018c21f847508ee01c474282010222006439f9257019a15e417588df13a9006621f847700e23a1410086fb22c6142426c841b13aa03441ff4017800e00cc025807100763a14001846900120034005806308ee11d40528431087e155c041864f108a017c0278d4f1b560164026400b802e001e00080a500b6002400686fb087e002c87b8007222630fc14487970a16088c27384d906cd002e5fc819b00120034005805b004a00645f3402597d22fac0088bfd04ba426c3a7875d0da60a247848bda801711a4343800b0aae016c004800d0df600040129113246630fc14480210446139c04780130caa07da012cbeb17b610c41308be8804310bc02d9113096e18ec2bc400b8aae11a45f5801117fa016c004800d0df600040cd800b17be00845ed911324660a245f3822309ce004c012813117c6388c0858be9011a097414d80f31319009602d92330026444c5f3828917d600445fe800117d2097414d802513b202347114025800201c45a58b4700b60d9c5fc865705e100860a287e4801711a402d843f16962d1c004800d187e00fc5ed8be302661f92004c00b17d600240058be700020294010842f00b62fe42b6820e8043002c00080a500222ff402d843f00122f9c1b48be904be0a6c4f28bf911660a1c5ed814b00623f240c6875d17c61d3c0b9870300822f7a005c009006600840528055004a0f9c02e803d0066000c234807100960da4008806d0092002c6058c71028e00d462285c3053631b42b6824100ca03d4720805104120fac3d581d1059a18ac68385b3071640fc06a400b80aa002c012814b1f921d6c3c487590ede0124001846922ea155c018806d07ce00f4019804b1aea09040328caf01ea3de40d58fb719c20564711400b804a052c024806d07ce3f243ad87890eba1d3c73f8011000600cc0058703198e36c46e680f908a205dc80b82410c560e2c683400b807a00cc038804b0006002c0e48a9b0056330c22f8072809301740244073807a15b41208a2f041101b6001803305a6020c32780330022000c23a8477087e009401e836900be013c6d58d6d1b62456c1148cf6804b00f401982d300062e7c03b8011004a11dc23a864f009e3602012c077087e01740198c510296000c2348cb100da135402f80491abe16ec713875d0eb21d6c07c8a9b0e9e1dbc3c480c70146002c0538257004a3392036c033000636046c3903f00d338740b640558066024c6a284351a7e0f9c1b48c39029630e40198d45000611a405291750022155c6ac81ff0dde18ac2a940498092314412f8c4480130024011c05b0043018c00bc0050065002600b8033012600cc038804b0006066c004803b08ee11d474280a5087e00841f3805516b23d94011877d003e114463040238066066c00180a5087e11d423b804b00e200ec7428b591eca017c635853d06d23184228824d003e13fc60c8a2302ba008c93d89b480bf01c41b240558006002423b84750066012c038803b1d0a0294008802103ae052c02a804f010a36c2027c43f009601c4742845119523a340de82bf0b0e02aa010c033014a01c45cf8d871b0211447468587057d00261b481d7000628e4027828b00d2052c03680210022017c6588009195d017e02f87590ede03e4061402186d2066c66280211b1101b6546803280d3013c1b4819b18163144010c2e101d20f9c0108ac8802f005c0528000802f2fac00b801117fa2fa414d85c300d205f40838bda80d3075c1b4819b01e6042c5ef81bb0141005e0088bfd087e00040388b4b168e2f8c09a8beb04e20f9c5f4915b21360db45fb874f05c2115426a875d17be093409d801717b501560088f6517a62e545cf8f3b16b1013e1b4823904e23142016c033000100961a680688033) (ReplayFast.packedGroup 4 0x71489f86a3244d010e0088003087e010c02492510389012632b84d92421010e69b8011000610fc3a587470d4e0c1c18480430e2e17042814029801200442a9911b038a19ec3538309068a3ce200fc43f0022002437780490052151c15e801f0e8100a60048011005600a4005803b1a6a344c79d8d0f008a341a024c5410dde1d0415e8009002210fc024801f838a007c05f828b221d012621f88768053002c615400580520012022c241000900f601e80048043008407f4025804a0fc2020c003092d00de01b802a807f000c256403b8006335a017c001005d00e60018c0a8067000c653402d800632ea014c02900c900ae002800b02a1000e001801500163492001c0070012005405080070056000a00ac0150009000e0088063005a000c01d847708ea193c01940378ca230aa01ac6ef0a0d00b6041802c8067013c016401380260352015c013240500a6025802c804b05ec016402180ae00b200fc0130e2e1af41e3401ba23e00b200cd03f0059004e038802c800b0014003c0a500590016002805b168e07d45fc4005800e2f92000c005002a0002002c00500c613547b380a48013003c0168095012600245f2400f80a6003c2e486550c8a196432b864d005a01bc15f800d0512024c0108f3c801f00b4221806f00a600341448c3f1606)) (q (ReplayFast.packedGroup 3 0x11435089990b6600841f58012801b007c002856d0b3a006c00680011b5500360048011005630ac6878d3500763cec6894005801a14dc3778017003e151c34e8009185600dc019803b1f9211c43ac91750fea34942ab80190036154c24285a5007a12fc07a8004802f151c698400d8dde00340048011005610fc01c86ef0052007c0068035087e0b5401f802b04ee00c403e8759090610fc16a8011000600743508049005a0efc28185570aca135c00b8040805b000c234838b22ea00642ab8cf7005a17dc2dd828e806b000c01a838b0032349201ccc7100720b5460c8047188900a628780110dde00a402186450ae2) (q (ReplayFast.packedGroup 2 0x401391170a9a40942a381f5214e13643a380250e2d001600280028013000c1fc800586d2003c0058c2b006e00cc0028d0f080e155c1034005802234d40018d130b8600ac14d8369001e041c61540038016000c002802f1a61000e377800d087e17dc2e38011003e00140018009078a154c0178d2f007a) (ReplayFast.packedGroup 0 0x8c0038015001634c431d801100061bec21f8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31290 : (runProg 6 (evenMask 217) (s31290,get4 s31290 0) p31290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R Z5111 u78 78),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6893 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2805⟩,⟨⟨Z300,(R Z4148 u78 78),Z300,Z300⟩,⟨Z1115,Z5338,Z1115,Z1115⟩,⟨(R Z2168 u98 98),(R (R (R Z7110 u40 40) u88 88) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2977 121)⟩,⟨⟨Z602,Z4424,Z602,Z602⟩,⟨(R u27 Z1363 27),Z5586,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2367,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2367,Z2367⟩,(R Z3233 u64 64)⟩,⟨⟨Z761,(R Z4908 u78 78),Z761,Z761⟩,⟨Z1512,(R (R Z6318 u40 40) u104 104),Z1512,Z1512⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R (R Z7652 u35 35) u40 40) u88 88) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),(R Z5139 u78 78),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),Z6930,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2854⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4224,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1161,Z5371,Z1161,Z1161⟩,⟨(R u44 Z2229 44),(R Z7190 u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u128 Z3089 128)⟩,⟨⟨Z642,Z4520,Z642,Z642⟩,⟨(R u91 Z1392 91),Z5809,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2417,(R Z7440 u52 52),Z2417,Z2417⟩,(R u128 Z3295 128)⟩,⟨⟨Z783,Z5029,Z783,Z783⟩,⟨Z1535,(R Z6484 u88 88),Z1535,Z1535⟩,⟨Z2678,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2678,Z2678⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z5176 u78 78),Z1031,Z1031⟩,⟨(R u101 Z1940 101),(R Z6960 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z478,Z4300,Z478,Z478⟩,⟨Z1214,Z5424,Z1214,Z1214⟩,⟨Z2276,(R (R Z7267 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨Z680,Z4614,Z680,Z680⟩,⟨(R u91 Z1425 91),(R (R Z5994 u4 4) u35 35),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u128 Z2464 128),(R Z7495 u85 85),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3311 128)⟩,⟨⟨(R u72 Z821 72),(R Z5073 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1564 27),(R (R Z6611 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2714 37),(R (R Z7805 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3884,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1098,Z5216,Z1098,Z1098⟩,⟨(R u121 Z2102 121),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z511 u78 78),Z4356,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1324,Z5484,Z1324,Z1324⟩,⟨(R u101 Z2317 101),(R (R (R Z7324 u40 40) u85 85) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z731,Z4688,Z731,Z731⟩,⟨(R Z1495 u85 85),(R (R Z6139 u40 40) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2560 34),(R (R Z7572 u85 85) u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3382⟩,⟨⟨Z901,(R Z5093 u78 78),Z901,Z901⟩,⟨Z1606,(R (R Z6770 u4 4) u35 35),Z1606,Z1606⟩,Z2780,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,(R Z5115 u78 78),Z933,Z933⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6908 u35 35),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2815⟩,⟨⟨(R Z324 u8 8),(R Z4162 u78 78),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1141,Z5349,Z1141,Z1141⟩,⟨Z2211,(R Z7139 u35 35),Z2211,Z2211⟩,(R u121 Z2981 121)⟩,⟨⟨Z612,Z4448,Z612,Z612⟩,⟨(R u91 Z1379 91),Z5678,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u78 78),(R Z7388 u52 52),(R Z2379 u78 78),(R Z2379 u78 78)⟩,(R u128 Z3241 128)⟩,⟨⟨Z766,(R Z4918 u78 78),Z766,Z766⟩,⟨Z1516,(R (R Z6370 u40 40) u104 104),Z1516,Z1516⟩,⟨Z2626,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2626,Z2626⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R Z5158 u78 78),Z985,Z985⟩,⟨(R u101 Z1893 101),(R Z6937 u35 35),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2858⟩,⟨⟨(R u1 Z415 1),Z4248,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1194,Z5386,Z1194,Z1194⟩,⟨(R u44 Z2233 44),Z7196,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3105⟩,⟨⟨(R Z666 u78 78),Z4536,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1396 27),Z5814,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2428,(R (R Z7457 u35 35) u52 52),Z2428,Z2428⟩,(R u128 Z3299 128)⟩,⟨⟨Z796,(R Z5059 u78 78),Z796,Z796⟩,⟨Z1544,(R (R Z6504 u40 40) u104 104),Z1544,Z1544⟩,⟨Z2686,(R (R (R Z7770 u35 35) u40 40) u104 104),Z2686,Z2686⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R Z5184 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1973 37),(R (R Z6967 u52 52) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z483,Z4314,Z483,Z483⟩,⟨Z1223,Z5432,Z1223,Z1223⟩,⟨(R u37 Z2285 37),Z7280,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨Z684,Z4628,Z684,Z684⟩,⟨(R u91 Z1429 91),(R (R (R Z5999 u4 4) u40 40) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7509 u88 88),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u128 Z3315 128)⟩,⟨⟨Z830,(R Z5077 u78 78),Z830,Z830⟩,⟨(R u27 Z1572 27),(R (R (R Z6616 u40 40) u52 52) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2734 101),(R (R Z7810 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3601⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4088,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1102,Z5281,Z1102,Z1102⟩,⟨Z2117,(R (R Z7010 u40 40) u104 104),Z2117,Z2117⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z550 91),Z4368,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z5508,Z1344,Z1344⟩,⟨Z2329,(R Z7338 u88 88),Z2329,Z2329⟩,(R u128 Z3195 128)⟩,⟨⟨Z738,Z4704,Z738,Z738⟩,⟨Z1500,(R (R Z6201 u40 40) u104 104),Z1500,Z1500⟩,⟨Z2574,(R (R Z7579 u35 35) u85 85),Z2574,Z2574⟩,Z3390⟩,⟨⟨Z910,(R Z5097 u78 78),Z910,Z910⟩,⟨Z1623,(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),Z1623,Z1623⟩,Z2791,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R Z5125 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1814 u100 100),(R Z6919 u85 85),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2830⟩,⟨⟨Z352,(R Z4180 u78 78),Z352,Z352⟩,⟨(R (R Z1145 u85 85) u88 88),Z5354,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R (R (R Z7148 u40 40) u52 52) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z616 u108 108),Z4464,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z5792,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z7405,Z2388,Z2388⟩,Z3251⟩,⟨⟨Z772,Z4957,Z772,Z772⟩,⟨Z1520,(R (R (R Z6418 u40 40) u85 85) u104 104),Z1520,Z1520⟩,⟨Z2639,(R (R Z7678 u52 52) u88 88),Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3833,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1011 u52 52),(R Z5163 u78 78),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1897 101),Z6943,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4260,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5400,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z672,Z4552,Z672,Z672⟩,⟨(R u27 Z1400 27),Z5837,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2432,Z2432⟩,(R u128 Z3303 128)⟩,⟨⟨(R Z802 u8 8),(R Z5064 u78 78),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1550 u78 78),(R (R (R Z6572 u35 35) u40 40) u104 104),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2695,(R (R (R Z7774 u35 35) u40 40) u104 104),Z2695,Z2695⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z5188 u78 78),Z1063,Z1063⟩,⟨(R u101 Z1997 101),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z495,Z4328,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5450,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2294 37),Z7296,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3178⟩,⟨⟨Z688,Z4652,Z688,Z688⟩,⟨Z1469,(R Z6052 u85 85),Z1469,Z1469⟩,⟨(R u121 Z2525 121),(R (R Z7540 u40 40) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨(R u65 Z866 65),(R Z5084 u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R (R Z6623 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2753,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4112,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1106,Z5308,Z1106,Z1106⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z7014 u40 40) u104 104),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z558 91),Z4388,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1351,Z5556,Z1351,Z1351⟩,⟨Z2345,Z7347,Z2345,Z2345⟩,(R u128 Z3199 128)⟩,⟨⟨Z752,Z4720,Z752,Z752⟩,⟨Z1504,Z6210,Z1504,Z1504⟩,⟨Z2585,(R (R (R Z7606 u40 40) u85 85) u104 104),Z2585,Z2585⟩,Z3417⟩,⟨⟨Z916,(R Z5101 u78 78),Z916,Z916⟩,⟨Z1635,(R (R Z6850 u4 4) u35 35),Z1635,Z1635⟩,Z2797,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z5132 u78 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R (R Z6924 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2839⟩,⟨⟨(R u72 Z390 72),Z4198,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1151,Z5362,Z1151,Z1151⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7173,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z622,Z4488,Z622,Z622⟩,⟨(R u91 Z1388 91),Z5799,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2400,(R Z7431 u88 88),Z2400,Z2400⟩,(R u128 Z3291 128)⟩,⟨⟨Z776,Z5021,Z776,Z776⟩,⟨Z1527,(R (R (R Z6461 u40 40) u88 88) u104 104),Z1527,Z1527⟩,⟨Z2646,(R Z7699 u35 35),Z2646,Z2646⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,(R Z5171 u78 78),Z1019,Z1019⟩,⟨(R u101 Z1902 101),(R (R Z6951 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 Z2890 128)⟩,⟨⟨Z455,Z4280,Z455,Z455⟩,⟨Z1206,Z5415,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7242,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z676,Z4600,Z676,Z676⟩,⟨(R u91 Z1421 91),Z5868,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2436 44),(R Z7479 u52 52),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u128 Z3307 128)⟩,⟨⟨Z810,(R Z5069 u78 78),Z810,Z810⟩,⟨(R u27 Z1554 27),(R (R Z6607 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2699 u100 100),(R (R Z7792 u35 35) u52 52),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1068,(R Z5192 u78 78),Z1068,Z1068⟩,⟨(R Z2086 u33 33),(R Z6980 u88 88),(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z507 u78 78),Z4342,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5477,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z7303 u52 52),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3182 u64 64)⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1477,(R (R Z6072 u40 40) u104 104),Z1477,Z1477⟩,⟨(R u34 Z2547 34),(R (R Z7544 u40 40) u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3375⟩,⟨⟨Z892,(R Z5088 u78 78),Z892,Z892⟩,⟨(R u91 Z1596 91),(R (R Z6722 u4 4) u35 35),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2776 u38 38),Z3620⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4132 u78 78),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,Z5320,Z1110,Z1110⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7060 u40 40) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u44 Z578 44),Z4408,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1355,Z5573,Z1355,Z1355⟩,⟨(R Z2353 u38 38),(R Z7364 u35 35),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3203⟩,⟨⟨Z757,Z4732,Z757,Z757⟩,⟨Z1508,(R (R Z6263 u40 40) u104 104),Z1508,Z1508⟩,⟨(R Z2591 u98 98),(R (R (R Z7610 u40 40) u85 85) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3443⟩,⟨⟨Z922,(R Z5107 u78 78),Z922,Z922⟩,⟨(R u128 Z1648 128),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2801,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R Z5112 u78 78),Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6901,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806⟩,⟨⟨(R Z321 u8 8),(R Z4154 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1138,Z5340,Z1138,Z1138⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7114 u52 52) u88 88),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z603,Z4428,Z603,Z603⟩,⟨(R u27 Z1371 27),Z5587,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2376,(R (R Z7374 u40 40) u104 104),Z2376,Z2376⟩,(R Z3234 u64 64)⟩,⟨⟨Z763,(R Z4910 u78 78),Z763,Z763⟩,⟨Z1513,(R (R Z6319 u40 40) u104 104),Z1513,Z1513⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R (R Z7661 u40 40) u88 88) u104 104),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),(R Z5141 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),(R Z6933 u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2855⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨Z1163,Z5372,Z1163,Z1163⟩,⟨(R u44 Z2230 44),Z7191,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u128 Z3091 128)⟩,⟨⟨Z643,Z4524,Z643,Z643⟩,⟨(R u91 Z1393 91),Z5811,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z7441,Z2418,Z2418⟩,(R u128 Z3296 128)⟩,⟨⟨Z787,Z5033,Z787,Z787⟩,⟨Z1537,(R (R Z6501 u40 40) u104 104),Z1537,Z1537⟩,⟨Z2680,(R (R Z7709 u40 40) u104 104),Z2680,Z2680⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R Z5177 u78 78),Z1035,Z1035⟩,⟨(R u101 Z1941 101),(R (R Z6962 u35 35) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z480,Z4301,Z480,Z480⟩,⟨Z1216,Z5425,Z1216,Z1216⟩,⟨(R u37 Z2278 37),(R (R (R Z7268 u40 40) u52 52) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z681,Z4616,Z681,Z681⟩,⟨(R u91 Z1426 91),(R (R Z5996 u4 4) u35 35),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2465,(R Z7498 u85 85),Z2465,Z2465⟩,(R u128 Z3312 128)⟩,⟨⟨Z822,(R Z5074 u78 78),Z822,Z822⟩,⟨(R u27 Z1565 27),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2716 37),(R (R Z7806 u40 40) u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3591⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3886,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1099,Z5218,Z1099,Z1099⟩,⟨(R u121 Z2106 121),(R Z7003 u35 35),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946⟩,⟨⟨(R u91 Z541 91),Z4358,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1328,Z5490,Z1328,Z1328⟩,⟨(R u101 Z2320 101),(R Z7332 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨Z732,Z4692,Z732,Z732⟩,⟨Z1496,(R (R Z6140 u40 40) u104 104),Z1496,Z1496⟩,⟨(R u34 Z2561 34),(R (R Z7573 u85 85) u88 88),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3384⟩,⟨⟨Z904,(R Z5094 u78 78),Z904,Z904⟩,⟨Z1614,(R (R (R Z6771 u4 4) u40 40) u104 104),Z1614,Z1614⟩,Z2781,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R Z5116 u78 78),Z934,Z934⟩,⟨Z1811,(R (R Z6909 u40 40) u104 104),Z1811,Z1811⟩,Z2824⟩,⟨⟨Z326,(R Z4164 u78 78),Z326,Z326⟩,⟨(R (R Z1142 u85 85) u88 88),Z5350,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,(R (R Z7141 u35 35) u52 52),Z2214,Z2214⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z613 u108 108),Z4452,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1380 91),Z5703,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u78 78),(R Z7392 u52 52),(R Z2380 u78 78),(R Z2380 u78 78)⟩,(R u128 Z3245 128)⟩,⟨⟨Z768,Z4943,Z768,Z768⟩,⟨Z1517,(R (R Z6371 u40 40) u104 104),Z1517,Z1517⟩,⟨Z2627,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2627,Z2627⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R Z5159 u78 78),Z989,Z989⟩,⟨(R u101 Z1894 101),(R (R Z6938 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2859⟩,⟨⟨(R u1 Z424 1),Z4252,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5387,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z7200,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z668 u78 78),Z4540,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1397 27),Z5815,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R Z7458 u35 35),Z2429,Z2429⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z798 u8 8),(R Z5060 u78 78),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1547 u78 78),(R (R (R Z6569 u35 35) u40 40) u104 104),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2688,(R (R (R Z7771 u35 35) u40 40) u104 104),Z2688,Z2688⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R Z5185 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1974 37),(R Z6968 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z484,Z4320,Z484,Z484⟩,⟨(R Z1224 u8 8),Z5443,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2287 37),Z7293,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3166⟩,⟨⟨Z685,Z4640,Z685,Z685⟩,⟨(R u91 Z1430 91),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R Z7510 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u128 Z3316 128)⟩,⟨⟨(R u1 Z836 1),(R Z5079 u78 78),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1580 91),(R (R Z6618 u40 40) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),(R (R (R Z7812 u40 40) u52 52) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4092,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1103,Z5283,Z1103,Z1103⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z7011 u40 40) u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z554 91),Z4372,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1345,Z5512,Z1345,Z1345⟩,⟨Z2339,(R (R Z7339 u52 52) u88 88),Z2339,Z2339⟩,(R u128 Z3196 128)⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨Z1501,(R (R Z6202 u40 40) u104 104),Z1501,Z1501⟩,⟨Z2578,(R (R (R Z7580 u40 40) u85 85) u104 104),Z2578,Z2578⟩,Z3412⟩,⟨⟨Z911,(R Z5098 u78 78),Z911,Z911⟩,⟨(R Z1628 u64 64),(R (R (R (R Z6821 u4 4) u40 40) u88 88) u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2792,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R Z5127 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u100 100),(R Z6920 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2832⟩,⟨⟨(R u72 Z380 72),(R Z4182 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1147 u88 88),Z5356,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z7149 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z617 u108 108),Z4468,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1384 91),Z5793,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R (R (R Z7415 u40 40) u85 85) u104 104),Z2389,Z2389⟩,Z3252⟩,⟨⟨Z773,Z4962,Z773,Z773⟩,⟨Z1521,(R (R (R Z6419 u40 40) u85 85) u104 104),Z1521,Z1521⟩,⟨Z2641,(R (R Z7683 u52 52) u88 88),Z2641,Z2641⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z5164 u78 78),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1898 101),Z6944,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z2884 u40 40) u52 52) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4261,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1199 u88 88),Z5401,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7232 u88 88),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u57 Z3124 57)⟩,⟨⟨Z673,Z4592,Z673,Z673⟩,⟨(R u27 Z1401 27),Z5841,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R Z7465 u40 40) u104 104),Z2433,Z2433⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z803 u8 8),(R Z5065 u78 78),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1551 u78 78),(R (R Z6588 u35 35) u52 52),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2696 u100 100),(R Z7782 u35 35),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1065,(R Z5189 u78 78),Z1065,Z1065⟩,⟨(R u101 Z1998 101),(R Z6976 u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z499,Z4334,Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5456,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2296 37),(R Z7298 u35 35),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3179 u64 64)⟩,⟨⟨Z689,Z4656,Z689,Z689⟩,⟨Z1470,(R (R Z6069 u40 40) u104 104),Z1470,Z1470⟩,⟨(R u121 Z2529 121),(R (R Z7541 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨(R u65 Z872 65),(R Z5085 u78 78),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),(R (R Z6624 u40 40) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2758,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4122 u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R u34 Z2135 34),(R Z7023 u52 52),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u57 Z2954 57)⟩,⟨⟨Z560,Z4396,Z560,Z560⟩,⟨Z1352,Z5557,Z1352,Z1352⟩,⟨Z2348,(R Z7349 u52 52),Z2348,Z2348⟩,(R u128 Z3200 128)⟩,⟨⟨Z753,Z4724,Z753,Z753⟩,⟨Z1505,(R Z6248 u88 88),Z1505,Z1505⟩,⟨(R Z2588 u98 98),(R (R (R Z7607 u40 40) u85 85) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3418⟩,⟨⟨Z918,(R Z5103 u78 78),Z918,Z918⟩,⟨(R u128 Z1636 128),(R (R (R Z6852 u4 4) u35 35) u52 52),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2798,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),(R Z5134 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1881 37),Z6926,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2841⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4204,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1152,Z5364,Z1152,Z1152⟩,⟨(R u44 Z2226 44),Z7177,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z628,Z4492,Z628,Z628⟩,⟨(R u91 Z1389 91),Z5805,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R Z7435 u35 35),Z2401,Z2401⟩,(R u128 Z3292 128)⟩,⟨⟨Z777,Z5022,Z777,Z777⟩,⟨Z1528,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1528,Z1528⟩,⟨Z2674,(R Z7702 u35 35),Z2674,Z2674⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z5172 u78 78),Z1025,Z1025⟩,⟨(R u101 Z1903 101),Z6953,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z2896 128)⟩,⟨⟨Z459,Z4284,Z459,Z459⟩,⟨Z1208,Z5416,Z1208,Z1208⟩,⟨(R u44 Z2242 44),(R (R (R Z7257 u35 35) u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z677,Z4604,Z677,Z677⟩,⟨(R u91 Z1422 91),Z5869,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,(R Z7483 u52 52),Z2439,Z2439⟩,(R u128 Z3308 128)⟩,⟨⟨(R u72 Z811 72),(R Z5070 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1558 27),(R (R Z6608 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2700,(R Z7794 u35 35),Z2700,Z2700⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5195,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z6983 u35 35),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z508 u78 78),Z4344,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5478,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),Z7304,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3184 u64 64)⟩,⟨⟨Z726,Z4672,Z726,Z726⟩,⟨Z1483,Z6090,Z1483,Z1483⟩,⟨Z2548,(R (R Z7567 u85 85) u88 88),Z2548,Z2548⟩,Z3376⟩,⟨⟨Z894,(R Z5089 u78 78),Z894,Z894⟩,⟨(R u91 Z1597 91),(R (R (R Z6723 u4 4) u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2777 u38 38),Z3632⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4140 u78 78),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z5327,Z1111,Z1111⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7074 u40 40) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z592,Z4412,Z592,Z592⟩,⟨Z1356,Z5579,Z1356,Z1356⟩,⟨(R Z2354 u38 38),(R (R Z7366 u35 35) u52 52),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3204⟩,⟨⟨Z758,(R Z4904 u78 78),Z758,Z758⟩,⟨Z1509,(R (R Z6264 u40 40) u104 104),Z1509,Z1509⟩,⟨(R Z2592 u98 98),(R (R (R Z7635 u40 40) u88 88) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3446⟩,⟨⟨Z924,(R Z5108 u78 78),Z924,Z924⟩,⟨(R u128 Z1651 128),(R (R (R Z6860 u4 4) u40 40) u104 104),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2802,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R Z5113 u78 78),Z931,Z931⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6902,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2811⟩,⟨⟨(R Z322 u8 8),(R Z4156 u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1139,Z5341,Z1139,Z1139⟩,⟨Z2170,(R (R Z7120 u40 40) u104 104),Z2170,Z2170⟩,(R u121 Z2979 121)⟩,⟨⟨Z605,Z4436,Z605,Z605⟩,⟨(R u27 Z1377 27),Z5676,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u78 78),(R (R Z7375 u40 40) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,(R u128 Z3239 128)⟩,⟨⟨Z764,(R Z4912 u78 78),Z764,Z764⟩,⟨Z1514,(R (R Z6320 u40 40) u104 104),Z1514,Z1514⟩,⟨Z2621,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2621,Z2621⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z5144 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),(R Z6934 u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2856⟩,⟨⟨(R u1 Z408 1),Z4232,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1164,Z5383,Z1164,Z1164⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7193 u35 35),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u128 Z3096 128)⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1394,Z5812,Z1394,Z1394⟩,⟨Z2420,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2420,Z2420⟩,(R u128 Z3297 128)⟩,⟨⟨Z789,Z5039,Z789,Z789⟩,⟨Z1539,(R (R Z6502 u40 40) u104 104),Z1539,Z1539⟩,⟨Z2682,(R (R Z7710 u40 40) u104 104),Z2682,Z2682⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R Z1036 u88 88),(R Z5180 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1958,(R (R (R Z6963 u40 40) u85 85) u104 104),Z1958,Z1958⟩,(R u121 Z2931 121)⟩,⟨⟨Z481,Z4304,Z481,Z481⟩,⟨Z1219,Z5427,Z1219,Z1219⟩,⟨(R u37 Z2281 37),(R (R Z7269 u40 40) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z682,Z4620,Z682,Z682⟩,⟨(R u91 Z1427 91),(R (R (R Z5997 u4 4) u40 40) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u128 Z2471 128),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R u128 Z3313 128)⟩,⟨⟨(R u72 Z823 72),(R Z5075 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1566 27),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),(R (R (R Z7808 u40 40) u52 52) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3596⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4050 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1100,Z5231,Z1100,Z1100⟩,⟨(R u121 Z2109 121),(R Z7004 u35 35),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z544 91),Z4360,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z5492,Z1329,Z1329⟩,⟨(R u101 Z2322 101),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨Z733,Z4696,Z733,Z733⟩,⟨(R Z1498 u85 85),Z6176,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2568,(R (R Z7575 u85 85) u88 88),Z2568,Z2568⟩,Z3386⟩,⟨⟨Z906,(R Z5095 u78 78),Z906,Z906⟩,⟨Z1617,(R (R (R Z6785 u4 4) u40 40) u104 104),Z1617,Z1617⟩,Z2788,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3787,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z935,(R Z5118 u78 78),Z935,Z935⟩,⟨(R Z1812 u100 100),Z6911,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2828⟩,⟨⟨(R u72 Z334 72),(R Z4168 u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5351,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R (R Z7146 u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z614 u108 108),Z4456,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),Z5705,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u78 78),(R Z7402 u35 35),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3246 128)⟩,⟨⟨Z770,Z4952,Z770,Z770⟩,⟨Z1518,(R (R Z6372 u40 40) u104 104),Z1518,Z1518⟩,⟨Z2630,(R (R Z7674 u52 52) u88 88),Z2630,Z2630⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,(R Z5161 u78 78),Z1000,Z1000⟩,⟨(R u101 Z1895 101),Z6940,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2863⟩,⟨⟨(R u65 Z434 65),Z4254,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5388,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7207 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z669 u78 78),Z4544,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1398 27),Z5816,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z7462 u40 40) u104 104),Z2430,Z2430⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z799 u8 8),(R Z5061 u78 78),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1548,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1548,Z1548⟩,⟨Z2691,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z2691,Z2691⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R Z5186 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1995 101),(R Z6971 u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z485,Z4322,Z485,Z485⟩,⟨(R Z1225 u8 8),Z5445,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2290 37),(R Z7294 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3167⟩,⟨⟨Z686,Z4644,Z686,Z686⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z7514 u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3319⟩,⟨⟨(R u1 Z842 1),(R Z5081 u78 78),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1584 91),(R (R Z6620 u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),(R (R (R Z7813 u40 40) u52 52) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3603⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4096,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1104,Z5299,Z1104,Z1104⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z555 91),Z4376,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1347,Z5552,Z1347,Z1347⟩,⟨Z2341,(R Z7344 u35 35),Z2341,Z2341⟩,(R u128 Z3197 128)⟩,⟨⟨Z749,Z4712,Z749,Z749⟩,⟨Z1502,(R (R Z6203 u40 40) u104 104),Z1502,Z1502⟩,⟨Z2580,(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),Z2580,Z2580⟩,Z3413⟩,⟨⟨Z913,(R Z5099 u78 78),Z913,Z913⟩,⟨(R Z1629 u64 64),(R (R (R Z6831 u4 4) u40 40) u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2794,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R Z5129 u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z6921,Z1817,Z1817⟩,Z2833⟩,⟨⟨(R u72 Z381 72),(R Z4184 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1148,Z5360,Z1148,Z1148⟩,⟨Z2222,(R (R Z7150 u40 40) u104 104),Z2222,Z2222⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R u91 Z1385 91),Z5796,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R (R Z7426 u40 40) u88 88) u104 104),Z2392,Z2392⟩,Z3257⟩,⟨⟨Z774,Z4970,Z774,Z774⟩,⟨Z1522,(R (R (R Z6420 u40 40) u85 85) u104 104),Z1522,Z1522⟩,⟨Z2642,(R Z7685 u88 88),Z2642,Z2642⟩,Z3508⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3837,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z5165 u78 78),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1899 101),(R Z6946 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2886⟩,⟨⟨(R u65 Z447 65),Z4264,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,Z5410,Z1202,Z1202⟩,⟨(R u44 Z2239 44),(R Z7239 u35 35),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z674,Z4594,Z674,Z674⟩,⟨(R u27 Z1403 27),Z5864,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R (R Z7466 u40 40) u104 104),Z2434,Z2434⟩,(R u128 Z3305 128)⟩,⟨⟨(R u72 Z808 72),(R Z5066 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1552 u78 78),(R (R Z6605 u40 40) u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2697 u100 100),(R (R Z7787 u35 35) u52 52),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1066,(R Z5190 u78 78),Z1066,Z1066⟩,⟨(R u101 Z1999 101),(R (R Z6978 u52 52) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z501,Z4336,Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5474,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z7299 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3180 u64 64)⟩,⟨⟨Z690,Z4664,Z690,Z690⟩,⟨Z1473,(R (R Z6070 u40 40) u104 104),Z1473,Z1473⟩,⟨Z2537,(R (R (R Z7542 u40 40) u52 52) u104 104),Z2537,Z2537⟩,Z3372⟩,⟨⟨(R Z878 u85 85),(R Z5086 u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R Z6660 u52 52),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2764,Z3616⟩⟩,⟨⟨⟨Z247,(R Z4124 u78 78),Z247,Z247⟩,⟨Z1108,Z5315,Z1108,Z1108⟩,⟨Z2150,Z7025,Z2150,Z2150⟩,(R u57 Z2955 57)⟩,⟨⟨Z565,Z4400,Z565,Z565⟩,⟨Z1353,Z5568,Z1353,Z1353⟩,⟨(R Z2350 u38 38),Z7350,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3201⟩,⟨⟨Z754,Z4728,Z754,Z754⟩,⟨Z1506,(R (R Z6261 u40 40) u104 104),Z1506,Z1506⟩,⟨Z2589,(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),Z2589,Z2589⟩,Z3420⟩,⟨⟨Z920,(R Z5104 u78 78),Z920,Z920⟩,⟨(R u128 Z1642 128),(R (R (R Z6857 u4 4) u40 40) u104 104),(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2799,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R Z5135 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z6928 u52 52),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4212,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1157,Z5366,Z1157,Z1157⟩,⟨(R u44 Z2227 44),(R (R Z7180 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052⟩,⟨⟨Z639,Z4504,Z639,Z639⟩,⟨(R u91 Z1390 91),Z5807,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R (R Z7436 u40 40) u104 104),Z2404,Z2404⟩,(R u128 Z3293 128)⟩,⟨⟨Z780,Z5025,Z780,Z780⟩,⟨Z1530,(R (R (R Z6463 u40 40) u88 88) u104 104),Z1530,Z1530⟩,⟨Z2675,(R (R Z7706 u40 40) u104 104),Z2675,Z2675⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z5174 u78 78),Z1029,Z1029⟩,⟨(R u101 Z1904 101),Z6956,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨Z471,Z4288,Z471,Z471⟩,⟨Z1210,Z5417,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7259 u35 35),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z678,Z4608,Z678,Z678⟩,⟨(R u91 Z1423 91),Z5871,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),(R (R Z7489 u85 85) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u128 Z3309 128)⟩,⟨⟨(R u72 Z812 72),(R Z5071 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1559 27),(R (R Z6609 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),(R (R Z7803 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3882,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1096,Z5205,Z1096,Z1096⟩,⟨(R u121 Z2096 121),(R (R Z6984 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z509,Z4352,Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5479,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z7305,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3186 128)⟩,⟨⟨Z728,Z4680,Z728,Z728⟩,⟨Z1489,(R (R Z6137 u40 40) u104 104),Z1489,Z1489⟩,⟨(R u34 Z2551 34),(R (R (R Z7569 u35 35) u85 85) u88 88),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3378⟩,⟨⟨Z896,(R Z5090 u78 78),Z896,Z896⟩,⟨(R u91 Z1598 91),(R (R (R Z6740 u4 4) u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2778 u38 38),Z3633⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4142 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,Z5331,Z1112,Z1112⟩,⟨(R Z2166 u108 108),(R (R Z7087 u40 40) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z593,Z4416,Z593,Z593⟩,⟨Z1357,Z5582,Z1357,Z1357⟩,⟨(R Z2355 u38 38),(R (R Z7371 u40 40) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3209⟩,⟨⟨Z759,(R Z4906 u78 78),Z759,Z759⟩,⟨Z1510,(R Z6304 u88 88),Z1510,Z1510⟩,⟨(R Z2593 u98 98),(R Z7637 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3447⟩,⟨⟨Z926,(R Z5109 u78 78),Z926,Z926⟩,⟨(R Z1653 u88 88),(R (R (R Z6861 u4 4) u40 40) u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2803,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,(R Z5114 u78 78),Z932,Z932⟩,⟨(R u36 (R u34 Z1727 34) 36),Z6906,(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,Z2813⟩,⟨⟨(R Z323 u8 8),(R Z4160 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1140,Z5345,Z1140,Z1140⟩,⟨Z2207,(R (R (R Z7137 u35 35) u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2980 121)⟩,⟨⟨Z608,Z4444,Z608,Z608⟩,⟨(R u91 Z1378 91),Z5677,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2378 u78 78),(R Z7384 u52 52),(R Z2378 u78 78),(R Z2378 u78 78)⟩,(R u128 Z3240 128)⟩,⟨⟨Z765,(R Z4917 u78 78),Z765,Z765⟩,⟨Z1515,(R (R Z6369 u40 40) u104 104),Z1515,Z1515⟩,⟨Z2623,(R (R (R (R Z7663 u40 40) u52 52) u88 88) u104 104),Z2623,Z2623⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R Z5146 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),Z6935,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2857⟩,⟨⟨(R u1 Z411 1),Z4244,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,Z5385,Z1193,Z1193⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7194 u40 40) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z665 u78 78),Z4532,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1395 27),Z5813,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R Z7455 u35 35),Z2427,Z2427⟩,(R u128 Z3298 128)⟩,⟨⟨Z793,(R Z5058 u78 78),Z793,Z793⟩,⟨Z1541,(R (R Z6503 u40 40) u104 104),Z1541,Z1541⟩,⟨Z2684,(R Z7719 u52 52),Z2684,Z2684⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),(R Z5181 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1972 37),(R Z6965 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z482,Z4308,Z482,Z482⟩,⟨(R Z1222 u8 8),Z5431,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2284 37),(R (R Z7270 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3155⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨(R u91 Z1428 91),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u128 Z2477 128),(R Z7506 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3314 128)⟩,⟨⟨(R Z826 u78 78),(R Z5076 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1571 27),(R (R (R Z6615 u40 40) u52 52) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),(R (R Z7809 u40 40) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3598⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4072,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1101,Z5233,Z1101,Z1101⟩,⟨Z2112,(R Z7006 u35 35),Z2112,Z2112⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z548 91),Z4364,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1330,Z5504,Z1330,Z1330⟩,⟨Z2325,(R Z7337 u88 88),Z2325,Z2325⟩,Z3194⟩,⟨⟨Z737,Z4700,Z737,Z737⟩,⟨(R Z1499 u85 85),(R Z6188 u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2571,(R (R Z7576 u85 85) u88 88),Z2571,Z2571⟩,Z3388⟩,⟨⟨Z908,(R Z5096 u78 78),Z908,Z908⟩,⟨Z1620,(R (R (R Z6798 u4 4) u40 40) u104 104),Z1620,Z1620⟩,Z2790,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z5124 u78 78),Z936,Z936⟩,⟨(R Z1813 u100 100),Z6917,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2829⟩,⟨⟨(R u72 Z335 72),(R Z4178 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5352,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R Z7147 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z615 u108 108),Z4460,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1382 91),Z5789,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7403 u40 40) u104 104),Z2382,Z2382⟩,(R u128 Z3247 128)⟩,⟨⟨Z771,Z4953,Z771,Z771⟩,⟨Z1519,(R (R (R Z6417 u40 40) u85 85) u104 104),Z1519,Z1519⟩,⟨Z2632,(R Z7676 u88 88),Z2632,Z2632⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1010 u4 4),(R Z5162 u78 78),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1896 101),(R Z6942 u52 52),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R (R Z2880 u40 40) u52 52) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4258,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5389,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2236 44),(R (R (R Z7219 u40 40) u85 85) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z670,Z4548,Z670,Z670⟩,⟨(R u27 Z1399 27),Z5820,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R Z7463 u40 40) u104 104),Z2431,Z2431⟩,(R u128 Z3302 128)⟩,⟨⟨(R Z801 u8 8),(R Z5062 u78 78),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1549 u78 78),(R (R (R Z6571 u35 35) u40 40) u104 104),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2694 u100 100),(R (R (R Z7773 u35 35) u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R Z5187 u78 78),Z1044,Z1044⟩,⟨(R u101 Z1996 101),(R (R Z6973 u35 35) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z488,Z4324,Z488,Z488⟩,⟨(R Z1227 u8 8),Z5448,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2291 37),(R Z7295 u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3175⟩,⟨⟨Z687,Z4648,Z687,Z687⟩,⟨Z1455,(R Z6050 u85 85),Z1455,Z1455⟩,⟨(R u121 Z2523 121),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3326⟩,⟨⟨(R u65 Z859 65),(R Z5083 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),(R (R Z6622 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2748 u85 85),(R (R Z7815 u40 40) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4100,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨(R u44 Z2130 44),(R (R Z7013 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z557 91),Z4380,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1350,Z5555,Z1350,Z1350⟩,⟨Z2342,(R (R Z7345 u40 40) u104 104),Z2342,Z2342⟩,(R u128 Z3198 128)⟩,⟨⟨Z751,Z4716,Z751,Z751⟩,⟨Z1503,(R (R Z6204 u40 40) u104 104),Z1503,Z1503⟩,⟨Z2582,(R (R Z7602 u35 35) u85 85),Z2582,Z2582⟩,Z3415⟩,⟨⟨Z914,(R Z5100 u78 78),Z914,Z914⟩,⟨(R Z1631 u64 64),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2796,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),(R Z5131 u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),(R Z6923 u35 35),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2837⟩,⟨⟨(R u72 Z384 72),(R Z4186 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1150,Z5361,Z1150,Z1150⟩,⟨(R u44 Z2224 44),(R Z7163 u52 52),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z621,Z4480,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5798,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R Z7428 u88 88),Z2398,Z2398⟩,Z3263⟩,⟨⟨Z775,Z5003,Z775,Z775⟩,⟨Z1524,(R Z6438 u85 85),Z1524,Z1524⟩,⟨Z2644,(R (R (R Z7697 u35 35) u40 40) u104 104),Z2644,Z2644⟩,Z3510⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3839,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1018,(R Z5168 u78 78),Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R Z6947 u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z2887 128)⟩,⟨⟨(R u65 Z450 65),Z4272,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1205,Z5413,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7240 u40 40) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z675,Z4596,Z675,Z675⟩,⟨(R u27 Z1404 27),Z5866,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R Z7475 u52 52),Z2435,Z2435⟩,(R u128 Z3306 128)⟩,⟨⟨Z809,(R Z5067 u78 78),Z809,Z809⟩,⟨Z1553,(R (R Z6606 u40 40) u104 104),Z1553,Z1553⟩,⟨(R Z2698 u100 100),(R (R Z7791 u35 35) u52 52),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,(R Z5191 u78 78),Z1067,Z1067⟩,⟨(R u101 Z2000 101),(R Z6979 u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z506 u78 78),Z4340,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5476,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z7301,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3181 u64 64)⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨Z1476,(R (R Z6071 u40 40) u104 104),Z1476,Z1476⟩,⟨Z2541,(R (R Z7543 u40 40) u104 104),Z2541,Z2541⟩,Z3373⟩,⟨⟨Z883,(R Z5087 u78 78),Z883,Z883⟩,⟨(R u91 Z1592 91),(R Z6676 u52 52),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2768,Z3619⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4128 u78 78),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,Z5318,Z1109,Z1109⟩,⟨Z2162,(R (R Z7045 u40 40) u104 104),Z2162,Z2162⟩,(R u57 Z2956 57)⟩,⟨⟨(R u44 Z569 44),Z4406,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1354,Z5570,Z1354,Z1354⟩,⟨(R Z2351 u38 38),(R (R (R Z7362 u35 35) u40 40) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3202⟩,⟨⟨Z755,Z4730,Z755,Z755⟩,⟨Z1507,(R (R Z6262 u40 40) u104 104),Z1507,Z1507⟩,⟨(R Z2590 u98 98),(R (R (R Z7609 u40 40) u85 85) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3441⟩,⟨⟨Z921,(R Z5106 u78 78),Z921,Z921⟩,⟨(R u128 Z1645 128),(R (R (R Z6858 u4 4) u40 40) u104 104),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2800,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),(R Z5136 u78 78),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6929,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2853⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4220,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1158,Z5370,Z1158,Z1158⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7182,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨(R u91 Z1391 91),Z5808,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,Z7438,Z2415,Z2415⟩,(R u128 Z3294 128)⟩,⟨⟨Z781,Z5026,Z781,Z781⟩,⟨Z1531,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1531,Z1531⟩,⟨Z2677,(R (R Z7707 u40 40) u104 104),Z2677,Z2677⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z5175 u78 78),Z1030,Z1030⟩,⟨(R u101 Z1939 101),(R (R Z6959 u85 85) u88 88),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z472,Z4298,Z472,Z472⟩,⟨Z1212,Z5422,Z1212,Z1212⟩,⟨(R u44 Z2246 44),(R (R Z7266 u40 40) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z679,Z4612,Z679,Z679⟩,⟨(R u91 Z1424 91),Z5872,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7493 u40 40) u85 85) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u72 Z820 72),(R Z5072 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1560 27),(R (R Z6610 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2710 37),(R (R (R Z7804 u40 40) u52 52) u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3577⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1097,Z5211,Z1097,Z1097⟩,⟨(R u121 Z2100 121),Z6986,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z510 u78 78),Z4354,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R Z7312 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z729,Z4684,Z729,Z729⟩,⟨(R Z1494 u85 85),(R (R Z6138 u40 40) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2558 34),(R (R (R (R Z7570 u40 40) u85 85) u88 88) u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3380⟩,⟨⟨Z898,(R Z5091 u78 78),Z898,Z898⟩,⟨Z1603,(R (R (R Z6756 u4 4) u40 40) u104 104),Z1603,Z1603⟩,(R Z2779 u38 38),Z3635⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z4144 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,Z5337,Z1114,Z1114⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z7099 u40 40) u85 85) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z596,Z4420,Z596,Z596⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨Z2356,(R (R Z7372 u40 40) u104 104),Z2356,Z2356⟩,Z3211⟩,⟨⟨Z760,(R Z4907 u78 78),Z760,Z760⟩,⟨Z1511,(R (R Z6317 u40 40) u104 104),Z1511,Z1511⟩,⟨Z2594,(R Z7638 u88 88),Z2594,Z2594⟩,Z3449⟩,⟨⟨Z927,(R Z5110 u78 78),Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6892 u35 35),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2804,Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31290 ok31290)
