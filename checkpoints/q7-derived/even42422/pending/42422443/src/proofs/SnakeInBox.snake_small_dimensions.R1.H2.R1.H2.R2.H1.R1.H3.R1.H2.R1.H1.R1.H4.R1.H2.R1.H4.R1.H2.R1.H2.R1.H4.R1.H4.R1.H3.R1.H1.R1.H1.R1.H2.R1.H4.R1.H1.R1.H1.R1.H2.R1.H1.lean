import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 131954483085370) (lf 2751766537) (lf 2751766537)) (node (lf 663623) (lf 783713199668428830) (lf 663623) (lf 663623)) (node (lf 132507124990128) (lf 891787497708224520) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 918820095555379338) (lf 123154967126112) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 35737416622121) (lf 1144037463741677664) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 837768490630152236) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 8707854071681992327180) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 756691608145297438) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 1134999474738790440) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 1080990366889197626) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841345) (lf 1153002877057892372) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 846763051944411276) (lf 125353654517804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401697948) (lf 7822176177757792567324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846502) (lf 16577151002) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440927) (lf 15838576720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 3959808045) (lf 1035935129564659776) (lf 3959808045) (lf 3959808045)) (node (lf 1695939) (lf 9298275992726942973982) (lf 1695939) (lf 1695939)) (node (lf 2023603) (lf 81373255860236) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 810731505138958360) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564880040) (lf 1135033563021803622) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 118211661586583) (lf 1008922871206674476) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 120955809267726) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893321) (lf 1035914785042776094) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 1144009972528431150) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358904033) (lf 8117306067439661121562) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 122608365592719) (lf 864786795295408174) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 1134992876326191132) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 17181892736) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 891802890871013412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350181) (lf 1035944475614822484) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465167) (lf 1080966176425066536) (lf 5436465167) (lf 5436465167)) (node (lf 7852433461) (lf 9395798028) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 1134990678310223896) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 711654512695427100) (lf 103916265447589) (lf 103916265447589)) (node (lf 136353804877976) (lf 139654083887148) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104664527069) (lf 7305604288900155785236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120409073885339) (lf 864783496760524840) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026805) (lf 1008923973939626070) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088905808) (lf 1144046261780856928) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 9482770504547611443392) (lf 140748495257636) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 29139809902597) (lf 837768496066019380) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115691421873) (lf 8265006121918684200988) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127639781) (lf 76974940848136) (lf 139104127639781) (lf 139104127639781)) (node (lf 3506497) (lf 8117459201921619902512) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92919001391241) (lf 92368641548328) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524477583) (lf 1117010364661170262) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 9371972902526925963304) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 8117360102938608271372) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283283) (lf 954848892238331932) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564857) (lf 963857191340261406) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 9371810779537410097204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358985967) (lf 738671708118220820) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537050976269) (lf 1134999474403246120) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1135043455203901560) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 9372081032898448162936) (lf 7315693605) (lf 7315693605)) (node (lf 3260687) (lf 130854501072956) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1080989265364287516) (lf 1630403) (lf 1630403)) (node (lf 13503584176538181550126) (lf 90169080578056) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3293521) (lf 122052099571780) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 1135014320964337722) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436383241) (lf 131951998894110) (lf 5436383241) (lf 5436383241)) (node (lf 1007733) (lf 1152996279988027400) (lf 1007733) (lf 1007733))) (node (node (lf 1215997190170861574) (lf 126456924602470) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474381414440) (lf 131956697751652) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269653364884) (lf 1135006070465789996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816731) (lf 5682263785514463297550) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546503) (lf 810734803673841694) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 105562780467244) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 8412724209487914467392) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590881) (lf 90170288537626) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8117414155484147122316) (lf 16107266092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1080956280014962716) (lf 1564735) (lf 1564735)) (node (lf 8121016421) (lf 16577331248) (lf 8121016421) (lf 8121016421)) (node (lf 3309861) (lf 129757136912476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 873787397950750854) (lf 3252619) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1342130966965354530) (lf 1116999922857476160) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 1035920280117411880) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 666609716033650700) (lf 1859795) (lf 1859795))) (node (node (lf 97316510998665) (lf 954846693215076376) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 136355549569144) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 1008923970718318636) (lf 16711868629) (lf 16711868629)) (node (lf 141304224768237) (lf 792711605111881742) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12416393353) (lf 1116999920575774750) (lf 12416393353) (lf 12416393353)) (node (lf 4094124059) (lf 864793392700719162) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194702) (lf 1080989269122383956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224751809) (lf 891797393983979546) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 999903581552459918) (lf 1008901983371526190) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9150368772665060474908) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 1112510065246175268) (lf 15906726115) (lf 15906726115)) (node (lf 3359031) (lf 891802891542118436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 1117009268907638868) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 9150449844055423057960) (lf 6375989263) (lf 6375989263)) (node (lf 16712114357) (lf 122055186694156) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 756690508633669660) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 810733704497758236) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 1080966176827719726) (lf 6376104027) (lf 6376104027)) (node (lf 9445872513900345131228) (lf 90169885884436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6862900449933387776138) (lf 963862688562855976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 1117015862554853472) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821469) (lf 1080990369707769956) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 11811815472) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 954862086377865268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 8412670146501176623132) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127590605) (lf 5460875831733246869512) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 8707854091473201627184) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92369178402950) (lf 95667176431662) (lf 92369178402950) (lf 92369178402950)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 9371981909726180720680) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8117414146134136815628) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 1026906486276390940) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 1116979578671136798) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 9150611980239078457396) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887615) (lf 792714903646765076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164998020038606868) (lf 107214061027372) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557187765) (lf 6198817663272125448220) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 98415418146824) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277077) (lf 14764703812) (lf 3277077) (lf 3277077))) (node (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 1080990364875931676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735727) (lf 120955406614536) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424597) (lf 1062970465587003460) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 954870336271843392) (lf 101716168319113) (lf 101716168319113)) (node (lf 876611) (lf 1080959578684112926) (lf 876611) (lf 876611)) (node (lf 2023669) (lf 999873890375827464) (lf 2023669) (lf 2023669))) (node (node (lf 9961593105864873598982) (lf 136352529252472) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783057) (lf 1135032463510175844) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104419007622332438) (lf 1116994970222805036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372081034554964132026) (lf 8191020979543525720078) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 864777999202385950) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 125353990062124) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 9371954901322555981888) (lf 69825364418591) (lf 69825364418591)) (node (lf 14167680482238421467232) (lf 108861986488346) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10551960982613777399830) (lf 136352529055788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 810733698323677212) (lf 8523358271) (lf 8523358271)) (node (lf 8121016361) (lf 2023492) (lf 8121016361) (lf 8121016361)) (node (lf 3244331) (lf 792723698934480932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 1144021520621748288) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 1144006672784916520) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 6936669403027247153164) (lf 8389599349) (lf 8389599349))) (node (node (lf 96766755192972) (lf 1026904287253135384) (lf 96766755192972) (lf 96766755192972)) (node (lf 1532083) (lf 139654084452478) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 1144037459110920236) (lf 16711868569) (lf 16711868569)) (node (lf 139105067180221) (lf 1071934784022282254) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738724379) (lf 92368305225768) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393243) (lf 1135009370343440442) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 1135039061720793172) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141303956250849) (lf 96768029491236) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 303139) (lf 1035923581135798318) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7084360458003596869660) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 135804584968260) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9445795905419894161444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3211649) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 9298113868637915480104) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 6493992581253686394892) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801187861) (lf 783712106397941788) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 963856091828633628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 1117024660661141550) (lf 14832853203) (lf 14832853203)) (node (lf 9335178535360133824700) (lf 108861583835156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8043618172539877081226) (lf 1026913083346157608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 1117018061578109028) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 1117024664285020260) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 130853695766576) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130211) (lf 1008913530995081268) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545776) (lf 1080981568782778396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135039063399416012) (lf 6051198663690790535176) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342661) (lf 1071960072789721148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1269899) (lf 102264246198330) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410598) (lf 1035951072684589152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879364) (lf 9298275998224501112872) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249018041) (lf 1062926485121695756) (lf 17249018041) (lf 17249018041))) (node (node (lf 954862087519248530) (lf 131951865454620) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564823) (lf 783718703803252776) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 9298023806540972556346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106334) (lf 891794094777991188) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121506572230805) (lf 107214866432044) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 8264852999531353325596) (lf 139100906021045) (lf 139100906021045)) (node (lf 134155788370084) (lf 135799081828364) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490073) (lf 17180917828) (lf 3490073) (lf 3490073))) (node (node (lf 11745419427) (lf 954870335869190202) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575865442498) (lf 1144046257217454108) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 738665110243147784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 1062958370958999622) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 1008913531800387648) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679555) (lf 1080989265498505246) (lf 1679555) (lf 1679555)) (node (lf 2007219) (lf 9445723832432693313544) (lf 2007219) (lf 2007219))) (node (node (lf 6420178585566483398790) (lf 139651064135806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607913) (lf 131956831969382) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038151) (lf 131954280759340) (lf 14967038151) (lf 14967038151)) (node (lf 70926889492541) (lf 96766553096206) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038683667218440) (lf 963857191004717086) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526441) (lf 139647641436204) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 1144046259633373248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002305) (lf 129752707727386) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 105014032031887) (lf 139651063988268) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 1008892084880769052) (lf 8523341855) (lf 8523341855)) (node (lf 827433) (lf 16577691740) (lf 827433) (lf 827433)) (node (lf 3178801) (lf 846766894463025188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 15906480269) (lf 9297942731852075089960) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 9445426597056309575692) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 131951597019160) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1144050657881211000) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950489) (lf 1144039658134208556) (lf 16711950489) (lf 16711950489)) (node (lf 141304224719037) (lf 84672327663636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10404369013426366930962) (lf 810740301231980584) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 1135012668878323776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 9150612004428334268512) (lf 70925010329693) (lf 70925010329693)) (node (lf 9482770506747171700960) (lf 11006509092) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1017911383462019235) (lf 1116999921649516590) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705601592) (lf 8412553052910864777244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639378441399517228) (lf 135804584968272) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3350935) (lf 96762392510512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668233) (lf 85771571781660) (lf 2751668233) (lf 2751668233)) (node (lf 7449485359) (lf 1035945571368353878) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 8486529186987256873000) (lf 6510223439) (lf 6510223439)) (node (lf 991351) (lf 8707601870102859120652) (lf 991351) (lf 991351))) (node (node (lf 86321931657363) (lf 837755301926486044) (lf 86321931657363) (lf 86321931657363)) (node (lf 516153) (lf 1116978479159509020) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 9297996781644673400884) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747998) (lf 129752305074196) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 51129237069845) (lf 131952670761000) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311925) (lf 1117019161089736806) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 1135039062928752742) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 12617121852) (lf 3293453) (lf 3293453))) (node (node (lf 125355601207458) (lf 1035935128759353396) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620096901296) (lf 9150593952646429409308) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826438291503) (lf 8117233999950018412552) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293515) (lf 108857020432452) (lf 3293515) (lf 3293515)))) (node (node (node (lf 147337511141389) (lf 116557897359444) (lf 147337511141389) (lf 147337511141389)) (node (lf 1071961176664227982) (lf 1117015865977405536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 1008901980485435436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615723) (lf 1062926485121794060) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 1134992877333479452) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 1026913083681701928) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 9150593969139103825978) (lf 139103053717661) (lf 139103053717661)) (node (lf 9408965512754617893054) (lf 8117459186528457113620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103914386137229) (lf 116561319460908) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 9371657643955939688476) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927751) (lf 16577101844) (lf 7449927751) (lf 7449927751)) (node (lf 3293467) (lf 130855172161606) (lf 3293467) (lf 3293467))) (node (node (lf 15503515783) (lf 1026922978950807610) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 756691601769955358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107185) (lf 7305703361494888349704) (lf 132507192107185) (lf 132507192107185)) (node (lf 3178845) (lf 1153043558988234832) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1116994971498381370) (lf 3288670217) (lf 3288670217)) (node (lf 5436399625) (lf 963857187447603230) (lf 5436399625) (lf 5436399625)) (node (lf 1153054011731837104) (lf 74772159954952) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112159850864778) (lf 123158389719136) (lf 112159850864778) (lf 112159850864778)) (node (lf 35737416605737) (lf 1035953267949748324) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 864790088797028396) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 9445723834631716569100) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 878294296917508126) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1144006673993547816) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 9298194943326812946490) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808609) (lf 8191345242015231868948) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 990878240020267148) (lf 125357412614188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1135012671898730652) (lf 8264898035527627112476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1108012517094375590) (lf 98416626008090) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490079) (lf 15972810832) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1342104577880981538) (lf 131954281373760) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794255) (lf 837761893560320040) (lf 1794255) (lf 1794255)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419))) (node (node (lf 79724190736521) (lf 878300893584719896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080961229026295952) (lf 1144040758518464614) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 131955623100460) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 129751902421006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094446217) (lf 131951999672350) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 837768496401563700) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 8486511196778003169364) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358904001) (lf 846761396904886298) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 855771350710796430) (lf 878307492130979886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 8412499009715336232988) (lf 12819325103) (lf 12819325103)) (node (lf 893035) (lf 98417297096740) (lf 893035) (lf 893035)) (node (lf 3424565) (lf 90165322743844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 131955623551060) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9150422822457658785832) (lf 7449731143) (lf 7449731143)) (node (lf 16980582645) (lf 108861046964236) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 756690508969213980) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983000) (lf 1135043453861691436) (lf 136354475983000) (lf 136354475983000)) (node (lf 139104664527037) (lf 693635711844433940) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102815008776339) (lf 878307491728326696) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 1144031962760986710) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 9298276029010826690656) (lf 15101321437) (lf 15101321437)) (node (lf 9482761497348356702400) (lf 103365904662576) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 55528894308389) (lf 878304193998700596) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 9150449837458353291292) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104396091621) (lf 630578719991365640) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 990888681219424304) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756688309946753158) (lf 107213659177000) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403519221927) (lf 1117010368419266646) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 1080990365681238056) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 8191147079233580695564) (lf 2089207) (lf 2089207))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1008893187614048286) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 8486511179185817124916) (lf 1810525) (lf 1810525)) (node (lf 141304358985951) (lf 8117306064141126238228) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 1144050654458658936) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 666607519627640840) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 140750105870396) (lf 3293455) (lf 3293455))) (node (node (lf 3154452519) (lf 1135006071473012788) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 9150611967044938924060) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 103363220307976) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342673) (lf 129749620490308) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 1144016569262653498) (lf 97318121824393) (lf 97318121824393)) (node (lf 565257) (lf 1116979577059901470) (lf 565257) (lf 565257)) (node (lf 958547) (lf 891787498379329544) (lf 958547) (lf 958547))) (node (node (lf 1216014782356905990) (lf 16107307147) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 1117018061242564708) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 864793387331960876) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 81373390077966) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429708439) (lf 878300893987373086) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 116557896908844) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 1080987068756918336) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590849) (lf 96767358402586) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 990895282651824268) (lf 16106676268) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592315) (lf 9150341751067296202780) (lf 4362592315) (lf 4362592315)) (node (lf 843877) (lf 16577429564) (lf 843877) (lf 843877)) (node (lf 3457321) (lf 130856648556636) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 1342130966965370914) (lf 1135012668542779456) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 131952669982760) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 8117234002149041668108) (lf 1859763) (lf 1859763))) (node (node (lf 792713258540826760) (lf 954870333587488792) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 434227) (lf 138554572365948) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 1117010363385823276) (lf 14430150809) (lf 14430150809)) (node (lf 141304224768221) (lf 8117414147233648443406) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 828746454143238280) (lf 1134993976845107230) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550665754) (lf 1008908580776837178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 9298185950421209350228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224686305) (lf 999883785980477466) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999903581552427150) (lf 1008913530592428078) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 9297942725255005323292) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 1112510066051481648) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 990882084149657636) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1135023663659057236) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 9371810772940340330536) (lf 7449731087) (lf 7449731087)) (node (lf 16980549861) (lf 129751768203276) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 837755302262030364) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 1080969475362652206) (lf 6241869851) (lf 6241869851)) (node (lf 9445872513900345131196) (lf 96766955749396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043492070650799079562) (lf 963877533915988008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 1135030261064368224) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 9150621013826612281444) (lf 140752589668572) (lf 140752589668572)) (node (lf 3514795) (lf 120958090969136) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 1080980469271134236) (lf 141300197728433) (lf 141300197728433)) (node (lf 9298240007368016167116) (lf 7305550239107557474312) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227973) (lf 891816085010546748) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92369178460297) (lf 107214061830190) (lf 92369178460297) (lf 92369178460297)) (node (lf 131403384938639) (lf 1026943869671735392) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 1117024660258488360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 891789696731480076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 810733705035423890) (lf 1026927927893983260) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466535) (lf 1134993977180651550) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 9371972909123995729972) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824415) (lf 846758098370002964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10478164998020038606860) (lf 98965375057964) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187741) (lf 711654505984540700) (lf 106115557187741) (lf 106115557187741)) (node (lf 134156258156770) (lf 135798813491208) (lf 134156258156770) (lf 134156258156770)) (node (lf 3375385) (lf 14898937924) (lf 3375385) (lf 3375385))) (node (node (lf 11745435815) (lf 864793392365174842) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 122054918258696) (lf 140203773485287) (lf 140203773485287)) (node (lf 3490133) (lf 1071977664975962180) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3244397) (lf 548899) (lf 548899)) (node (lf 101716705222793) (lf 963875882702389312) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 8264979101420431556638) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 1062924286098538504) (lf 2056437) (lf 2056437))) (node (node (lf 87420906365063) (lf 138548129915004) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607919) (lf 1144039659006836836) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 1135009369000722476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 84671925010446) (lf 2072701) (lf 2072701))) (node (node (lf 1261021641035644936) (lf 878307491057238046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622761) (lf 16107307052) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 9298185939426093072448) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002361) (lf 10335420442) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777367054) (lf 138547794247724) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 837755296490553372) (lf 4228341791) (lf 4228341791)) (node (lf 843817) (lf 16577511494) (lf 843817) (lf 843817)) (node (lf 3260715) (lf 792723699739787300) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 7315267629) (lf 963886877818667092) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 7895990182247599030312) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131109) (lf 693631312992616460) (lf 8121131109) (lf 8121131109))) (node (node (lf 96766755192968) (lf 1026927927625547800) (lf 96766755192968) (lf 96766755192968)) (node (lf 1466531) (lf 1135043454868357240) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 1035953265466703916) (lf 16711950549) (lf 16711950549)) (node (lf 139105067049149) (lf 8117459183229922230286) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10404224882845128286226) (lf 107213658357800) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001528610971) (lf 1008911879311720512) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371950412022486253726) (lf 9298276022413756923988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141303956250817) (lf 103365099356196) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11208532131) (lf 131953073414190) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 9297969746852769595420) (lf 70922862567473) (lf 70922862567473)) (node (lf 68726792429613) (lf 135805658841156) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440955) (lf 846773491532791856) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 9328681004) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 1008923973604081750) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 8412724196293774934056) (lf 16040845519) (lf 16040845519)) (node (lf 16443547829) (lf 6936714439023520940044) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 878297595318222876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1008892088102420508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 1135039059170656302) (lf 16846135515) (lf 16846135515)) (node (lf 9445872510601273245884) (lf 9932767252) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1135032460087623780) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 9298276031209849946212) (lf 15369789603) (lf 15369789603)) (node (lf 3195149) (lf 140749300564016) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436579) (lf 1026919680415924276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231151800) (lf 9371909845535072895004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135037413930598604) (lf 666607516205088776) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162443) (lf 1153024867290349628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 107214867136570) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 131956428857440) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544200348022960848916) (lf 9372080988917983051816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284664) (lf 891789697402585100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087519273109) (lf 131954482839580) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2023615) (lf 837761899331797032) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 9371810782835944980538) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099734106302) (lf 81369229721620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386186381) (lf 105562444922924) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 8412426952121298173980) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260004) (lf 98415686582284) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162395) (lf 13288210502) (lf 3162395) (lf 3162395))) (node (node (lf 15503515811) (lf 963872584167505978) (lf 15503515811) (lf 15503515811)) (node (lf 963883583311200390) (lf 9298275991627431346204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9372026984762365821102) (lf 738665111048454152) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3424599) (lf 1071965570347958342) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 1026926277485690944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794253) (lf 9150611968144450551838) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 9445732839631948070920) (lf 2056439) (lf 2056439))) (node (node (lf 7600770206283894702214) (lf 878287699444989976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030800529) (lf 1117019160754192486) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038103) (lf 1116998268757737516) (lf 14967038103) (lf 14967038103)) (node (lf 70926889361469) (lf 103363622961166) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1261038683667202056) (lf 1008893187278503966) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526425) (lf 1008901983707070510) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 9298276011418640646208) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358969585) (lf 130852219371546) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 122606218076303) (lf 810743599766863918) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 1026906483658686492) (lf 12953575611) (lf 12953575611)) (node (lf 991273) (lf 16577708126) (lf 991273) (lf 991273)) (node (lf 3211569) (lf 7305757420083579682852) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 1026937272601968724) (lf 4094009357) (lf 4094009357)) (node (lf 1695823) (lf 9371729708147047514152) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 90169349013516) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 131954482806808) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1144052853146370172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354475983060) (lf 1117019159478976556) (lf 136354475983060) (lf 136354475983060)) (node (lf 141304224653533) (lf 6051225691885624573972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10404369013426501148690) (lf 878300894658461736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126003273486450842) (lf 1144019868133081152) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 9298185957018279116896) (lf 70925010329681) (lf 70925010329681)) (node (lf 9482770506747171700928) (lf 120957285662756) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1351717) (lf 1135002772938129454) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 1080966175619760156) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1639378441399468076) (lf 140754065293392) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3375425) (lf 990888681219326000) (lf 3375425) (lf 3375425)))) (node (node (node (lf 84122371432583) (lf 107212853870620) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060943) (lf 1035945575126450262) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580942) (lf 1080989266169593896) (lf 184724396580942) (lf 184724396580942)) (node (lf 1040503) (lf 9445471633052583362572) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190675) (lf 878304192388087836) (lf 99516071190675) (lf 99516071190675)) (node (lf 466967) (lf 1134992877669023772) (lf 466967) (lf 466967)) (node (lf 14967070875) (lf 8412580087702768582708) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747966) (lf 130851816718356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 33537051025421) (lf 131954482937896) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 136355549151352) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 1135043461646352504) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 120958896275516) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682362613922) (lf 131953476067380) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 13503584176538450182222) (lf 8191020976244990836744) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342667) (lf 999907975236206660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1206988891270258692) (lf 116561319952468) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1450033) (lf 1135030260728823904) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 131953072652332) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 1071933684510752780) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 1035920282936459304) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 8486529196882861523002) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2105473) (lf 8781541973183208931348) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 117660831105068) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 756690502258327580) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 738671710735466516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326235) (lf 140750776959046) (lf 3326235) (lf 3326235))) (node (node (lf 8486285992611741450374) (lf 1026927929907249210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436399685) (lf 6420223629252828135454) (lf 5436399685) (lf 5436399685)) (node (lf 141303419363505) (lf 792708306576998408) (lf 141303419363505) (lf 141303419363505)) (node (lf 3195229) (lf 8707863122861712195676) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 89462576903014139050622984) (lf 1116999922454822970) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 581641) (lf 1008893184392396830) (lf 581641) (lf 581641)) (node (lf 140753663541424) (lf 990866690986770440) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 112160656171146) (lf 125353990381668) (lf 112160656171146) (lf 112160656171146)) (node (lf 1369121227842879528) (lf 1035953271707844708) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443416725) (lf 1008905279020367916) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 8707863078881247084556) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 107212987269150) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 98965710602284) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 1117024661466447930) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808577) (lf 9445723839029763080212) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 990895282651873428) (lf 126453166161964) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1135011022429913244) (lf 8412471988117571960860) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1108016365720617126) (lf 1112511164086730778) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178789) (lf 17180917840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1342130966160048162) (lf 131954483134528) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 954855485616783400) (lf 1925327) (lf 1925327)) (node (lf 2056403) (lf 6936642381429482881036) (lf 2056403) (lf 2056403))) (node (node (lf 97316511015053) (lf 864774700667502616) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080969475564880016) (lf 1144040762276560998) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 1117009263874179116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 130851414065166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268876937) (lf 131954482855966) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405299277976) (lf 864790094165835828) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 1080987070099095636) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358772929) (lf 8117414153830718210074) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999886538786652302) (lf 954858787842981934) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 8486285986010308657180) (lf 12819325087) (lf 12819325087)) (node (lf 909419) (lf 135800692441124) (lf 909419) (lf 909419)) (node (lf 3506485) (lf 990882084149559332) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 131955624009812) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181903) (lf 9297996775047603634216) (lf 5302181903) (lf 5302181903)) (node (lf 16712114405) (lf 9395896332) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 1143997877564981272) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 85771571003420) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354475966616) (lf 1144050653250650156) (lf 136354475966616) (lf 136354475966616)) (node (lf 139104664395965) (lf 8117261028144852451348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120407194820755) (lf 954855489308098600) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026781) (lf 1026943870007279712) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490653) (lf 9372063005305799114848) (lf 141302345490653) (lf 141302345490653)) (node (lf 3318163) (lf 11811717168) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 864790093830291508) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9298023790048298139676) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057823949) (lf 8117197971152999383048) (lf 132507057823949) (lf 132507057823949)) (node (lf 3547567) (lf 999895880608383024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 83572548509830) (lf 9664815148) (lf 83572548509830) (lf 83572548509830)) (node (lf 105015240155279) (lf 1135024763170685014) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 9150620980841263448104) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 8707655913298387664908) (lf 2023655) (lf 2023655))) (node (node (lf 117108525703317) (lf 1008892087766876188) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 1026907586123563038) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1080987067951611956) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985919) (lf 8191093040436098662420) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 51131384569877) (lf 1144006673658003496) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 1144052853481914492) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162274341) (lf 16577003528) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326223) (lf 13288128580) (lf 3326223) (lf 3326223))) (node (node (lf 6912548903) (lf 1135014320561684532) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9298185919634883772444) (lf 1859779) (lf 1859779)) (node (lf 132507192058063) (lf 9127362568) (lf 132507192058063) (lf 132507192058063)) (node (lf 3375445) (lf 130849266335812) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 1144021520219095098) (lf 101716705222821) (lf 101716705222821)) (node (lf 663561) (lf 1144001175226777630) (lf 663561) (lf 663561)) (node (lf 1007699) (lf 8117459179931387346952) (lf 1007699) (lf 1007699))) (node (node (lf 1216014783430647814) (lf 16107724944) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524493969) (lf 1117018065000661092) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104422856248672326) (lf 1008908577555300396) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250171) (lf 6936642382528994508814) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 837756401438113822) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 117657408553004) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 9150593972437638709312) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889394241) (lf 103364428267546) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1302559) (lf 16107724844) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 9297915703657241051164) (lf 4362592303) (lf 4362592303)) (node (lf 6913040425) (lf 557107) (lf 6913040425) (lf 6913040425)) (node (lf 3162411) (lf 140752253354076) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 1135014321366990912) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 1116985074618040360) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 9445399575458545303564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79724123619464) (lf 963853892469833752) (lf 79724123619464) (lf 79724123619464)) (node (lf 483379) (lf 138554572824700) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 1144031961552699436) (lf 16711950551) (lf 16711950551)) (node (lf 141304224768189) (lf 990869989521653774) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1026922979286351930) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 1080990368634028116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224686273) (lf 1062934181703188506) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8191210140077751713934) (lf 1026916381881040942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9371729701549977747484) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 135802974158916) (lf 16040943843) (lf 16040943843)) (node (lf 3506487) (lf 8707854084876131860516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 1135023667417153620) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 8265096200508301541416) (lf 14966972615) (lf 14966972615)) (node (lf 16980549845) (lf 130851279847436) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190542357) (lf 85771235459100) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 864776900026302492) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 1080980470479093806) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345000124) (lf 103364025614356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539944263818) (lf 1008898684836642856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 1144037460319125600) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 9298194966416557129828) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 122057602613296) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 963869285632622644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695665) (lf 9298113862040845713436) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135039063399416036) (lf 5682263782215928414216) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 990895278289092668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155211) (lf 98965711314996) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 1026943873429831776) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 1135039058768003112) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 76971183210508) (lf 17249018101) (lf 17249018101))) (node (node (lf 954848893111279762) (lf 1035913685531148316) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466519) (lf 1144001176435408926) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 1080969476167958586) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824383) (lf 7305757411287486660628) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86322065875085) (lf 107214463729708) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 6420178592157042720796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260004) (lf 1153057303420731400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408153) (lf 15838576708) (lf 3408153) (lf 3408153))) (node (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 6912925767) (lf 1117024659453181980) (lf 6912925767) (lf 6912925767)) (node (lf 140203773452463) (lf 130851011411976) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539285) (lf 990900775847329862) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 963877535526600768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188972610) (lf 9150539910550412492830) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2007267) (lf 1152996279988125704) (lf 2007267) (lf 2007267))) (node (node (lf 96217938927759) (lf 138551552508028) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849681) (lf 1144039662764933220) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967038163) (lf 1144016568389681196) (lf 14967038163) (lf 14967038163)) (node (lf 70926889607277) (lf 6936669404126758780942) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1261038683667218452) (lf 954849991749959710) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622745) (lf 136349106503724) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 1117024661869101120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002353) (lf 120956614574106) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 87421577519247) (lf 138551552344108) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 864776894657429532) (lf 8523341883) (lf 8523341883)) (node (lf 991333) (lf 1466448) (lf 991333) (lf 991333)) (node (lf 3309867) (lf 8117360116132747804708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 4094009381) (lf 963886881576763476) (lf 4094009381) (lf 4094009381)) (node (lf 15906611405) (lf 8486285992607378423848) (lf 15906611405) (lf 15906611405)) (node (lf 8121131093) (lf 693631313797922828) (lf 8121131093) (lf 8121131093))) (node (node (lf 96766755176584) (lf 1035911486507892760) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 131956696973356) (lf 15101239449) (lf 15101239449)) (node (lf 141304224719085) (lf 990869989521752078) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10404368998033204142098) (lf 783718703467708456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855787295844221082) (lf 131954281414720) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 9372062998708729348180) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 11006410788) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15235063971) (lf 131954482987054) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779568176) (lf 7084387479601361141788) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1639378441399517284) (lf 108863664291910) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506491) (lf 8707709976285125509168) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 83572548526104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1026938372113596502) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 9150593959243499175976) (lf 14966972559) (lf 14966972559)) (node (lf 16443416757) (lf 738667309266403340) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840616371454885892) (lf 810733704162213916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002839869819446395028) (lf 1026906486611935260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 1144046258425413678) (lf 14832853147) (lf 14832853147)) (node (lf 2089087) (lf 120956211920916) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 1035920282600914984) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 1144039659342381156) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 9372063007504822370404) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 12617023548) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1026927929504596020) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151792) (lf 8412724189696705167388) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1135039063399366860) (lf 7305577260705321746440) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195211) (lf 8117459208518689669180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 147336437276676) (lf 105562781081664) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176731410574) (lf 131956429316192) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879316) (lf 837765192095219756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 990868890010124300) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 1237015) (lf 1237015)) (node (lf 1368215) (lf 954855489643642920) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 1080980471284400186) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445881521099733975230) (lf 990873288056537108) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121506572230797) (lf 107215269134380) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 1080950782456741916) (lf 106115557138589) (lf 106115557138589)) (node (lf 134156258156708) (lf 1112510063635562508) (lf 134156258156708) (lf 134156258156708)) (node (lf 3195163) (lf 120959567364166) (lf 3195163) (lf 3195163))) (node (node (lf 11745419399) (lf 1008908580441292858) (lf 11745419399) (lf 11745419399)) (node (lf 1035941177349128326) (lf 9372062967922403770396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372022478413690945710) (lf 8117306057544056471560) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3490135) (lf 999920069864292432) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 828759099802173576) (lf 1026927930309902400) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925325) (lf 1117024659587399710) (lf 1925325) (lf 1925325)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 756688309610414104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132504104607889) (lf 1117019164512288870) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430036119) (lf 1135012667535654956) (lf 14430036119) (lf 14430036119)) (node (lf 68726792364093) (lf 9530015758) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84122774184073) (lf 1026907585788018718) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 131953073455150) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 9372062987713613070400) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358969569) (lf 6936714446720102334490) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 122608365592731) (lf 878300895061114926) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 131951864676380) (lf 12953575599) (lf 12953575599)) (node (lf 1621361843396968488) (lf 16577822828) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3309873) (lf 8117414159328276348964) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 7315365933) (lf 1026937276360065108) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 7084360464600666636328) (lf 6376005711) (lf 6376005711)) (node (lf 8389566517) (lf 96766418878476) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 1116976279800709144) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1144052856904466556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159665344664) (lf 136355548954668) (lf 123159665344664) (lf 123159665344664)) (node (lf 141304224653501) (lf 6936669407425293664276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 102815008792731) (lf 837761898996252712) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 1008922874427998292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313297) (lf 1117024664016584800) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506747171569856) (lf 122056797306916) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568816) (lf 9150422815860589019164) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 132507057873125) (lf 1112511168515915868) (lf 132507057873125) (lf 132507057873125)) (node (lf 3408193) (lf 1071953475719954480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 86871083409438) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154436111) (lf 131955757768790) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 9150611973642008690728) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 792710504794947596) (lf 974951) (lf 974951))) (node (node (lf 99516339626131) (lf 864776899690758172) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123072213014) (lf 1144000076923781148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 9150449850652492824628) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634616894) (lf 6936714443421567451156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51129237069837) (lf 1116985075893731368) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 138554572406908) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520101) (lf 1144050660901109880) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162383) (lf 122058407919676) (lf 3162383) (lf 3162383))) (node (node (lf 125356406513826) (lf 131954483036212) (lf 125356406513826) (lf 125356406513826)) (node (lf 565315) (lf 9371954881531346681884) (lf 565315) (lf 565315)) (node (lf 13503516619794991923246) (lf 84671522357256) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178833) (lf 1071965570347876420) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112710479126669) (lf 117657408987222) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 1135030264486920288) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 1135002771930857516) (lf 14295916693) (lf 14295916693)) (node (lf 8523833403) (lf 1152998479011381260) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893331) (lf 1144000076588236828) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 131952670801960) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 9150611983537613340730) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841401) (lf 990873288056635412) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121508719730837) (lf 123154631229484) (lf 121508719730837) (lf 121508719730837)) (node (lf 864795044787683484) (lf 6420223628153316507676) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 131407143297191) (lf 98416223354900) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490077) (lf 14764703824) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 1035930178205564986) (lf 1384489) (lf 1384489)) (node (lf 581701) (lf 8412471989217083588638) (lf 581701) (lf 581701)) (node (lf 141303419347121) (lf 8117360100739585015816) (lf 141303419347121) (lf 141303419347121)) (lf 3244381))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 1135009370007896122) (lf 97318121824421) (lf 97318121824421)) (node (lf 663621) (lf 1026907583170314270) (lf 663621) (lf 663621)) (node (lf 140753663525040) (lf 999873890375729160) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1171471) (lf 125357412974692) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 131956697292900) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206549) (lf 1116991671687872556) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816747) (lf 9445795892225754628108) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642899) (lf 878297595452440606) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 102264245534764) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1135039059975962682) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 9445795896623801139220) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 990895282651873420) (lf 126456924258348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1135012671898681500) (lf 8486258964412544385052) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9076870067985174806694) (lf 16577232932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227941) (lf 122060555403356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370924) (lf 1116998270033264704) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 1026913080728453160) (lf 1695883) (lf 1695883)) (node (lf 2056371) (lf 666609715228344332) (lf 2056371) (lf 2056371))) (node (node (lf 97316511015049) (lf 878307490654584856) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080969475564830864) (lf 136355549110392) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101255893) (lf 1135023662652096556) (lf 15101255893) (lf 15101255893)) (node (lf 114852675792886373586534460) (lf 792711604306575374) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393365) (lf 1116979578335592478) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1008905282241953844) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 9298167936022699835476) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751857) (lf 8191201130125690634266) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 999903581552459926) (lf 963865987097739310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 1080959578549895196) (lf 17114325179) (lf 17114325179)) (node (lf 16040960235) (lf 135800692539428) (lf 16040960235) (lf 16040960235)) (node (lf 3522869) (lf 1062939679261229092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 1117009265149542484) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 8265006128515753967656) (lf 7449862223) (lf 7449862223)) (node (lf 16712114389) (lf 120955675049996) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 783712106733486108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 1144052852273938476) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 9445426601454356086804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120409073901723) (lf 954870334661230632) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 131956428898400) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 9372081019704308629600) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 108863462883376) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044227608610) (lf 878307492533633076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 9371810766343270563868) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091597) (lf 8190984947447971807240) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178821) (lf 8191345257408394657840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368641532038) (lf 13087408172) (lf 92368641532038) (lf 92368641532038)) (node (lf 131404458762415) (lf 1144031962425442390) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 9298194933431208296488) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 846753700323491852) (lf 2023639) (lf 2023639))) (node (node (lf 117110136316053) (lf 1008913529384468508) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 131951999713310) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 9150593965840568942644) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887647) (lf 7305703368091958116372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1080987066072563736) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681061) (lf 1112497968739041288) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227925) (lf 655428) (lf 3227925) (lf 3227925))) (node (node (lf 6912598055) (lf 1144013270727770164) (lf 6912598055) (lf 6912598055)) (node (lf 6778691653) (lf 9371972895929856196636) (lf 6778691653) (lf 6778691653)) (node (lf 132507192058031) (lf 9127460872) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391829) (lf 140746078945348) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 954868683447631936) (lf 97318121808009) (lf 97318121808009)) (node (lf 745539) (lf 8264925058224903012382) (lf 745539) (lf 745539)) (node (lf 111830139851395718072385586) (lf 990866690986868744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014783430770703) (lf 136349106659448) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132503030849705) (lf 1135032459752079460) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 131953878057004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 8117234003248553295886) (lf 16846119099) (lf 16846119099))) (node (node (lf 7895918115861830975622) (lf 878304192522305566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 123154966773804) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 9298167925027583557696) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926620958785) (lf 10335322138) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 136348770959404) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592287) (lf 9371702679952213475356) (lf 4362592287) (lf 4362592287)) (node (lf 991335) (lf 1466436) (lf 991335) (lf 991335)) (node (lf 3195179) (lf 140752387571806) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 4094042157) (lf 1144019867797536832) (lf 4094042157) (lf 4094042157)) (node (lf 1794187) (lf 1134999473395957800) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 84671790792716) (lf 2007157) (lf 2007157))) (node (node (lf 792713258540826760) (lf 1008889888743620632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482931) (lf 139654083993726) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 1135030259721961516) (lf 15101255833) (lf 15101255833)) (node (lf 139105067180253) (lf 999877188910612494) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 32437673631771) (lf 1144001176099864606) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528627387) (lf 1116994971833925690) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161129118) (lf 1117024663211278420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224555201) (lf 9445795899922336022554) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1335331) (lf 1026927929101942830) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 6862999529118679597084) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846282987) (lf 12013142084) (lf 16846282987) (lf 16846282987)) (node (lf 3522871) (lf 9445723847825856102436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 1144030862913814612) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714439) (lf 1080980470076440616) (lf 16040714439) (lf 16040714439)) (node (lf 16980549813) (lf 140746884644876) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801155093) (lf 107212853051420) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 954848892573876252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967087323) (lf 1080987067548958766) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513899808129212) (lf 9932668948) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 131956697333860) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 9371981942711529554020) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 129754184122416) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063587) (lf 1008905281906409524) (lf 99517145063587) (lf 99517145063587)) (node (lf 869299194305118384) (lf 8265105201110486532124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080994218402152652) (lf 81372987424776) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293509) (lf 1062952873400762428) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1171595) (lf 107214464483380) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 1035951068926492768) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 1144046258022760488) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 990868890010025996) (lf 16712114361) (lf 16712114361))) (node (node (lf 954862087250813074) (lf 1035935127148740636) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564839) (lf 92368640770088) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 9150449853951027707962) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 8117414150532183326740) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914386186389) (lf 102259078152236) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665309) (lf 7895918118056491204636) (lf 103916399665309) (lf 103916399665309)) (node (lf 129757741858980) (lf 16577036300) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424537) (lf 15972810820) (lf 3424537) (lf 3424537))) (node (node (lf 15503532199) (lf 954865384912748602) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044231) (lf 1135039057962696732) (lf 127008023044231) (lf 127008023044231)) (node (lf 9372026984762366017742) (lf 6936714436824497684488) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3359063) (lf 999907975236288582) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 828759099802173604) (lf 1008911878976176192) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695949) (lf 1080987066475216926) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 8191345235418162102280) (lf 2007251) (lf 2007251))) (node (node (lf 113810124972175) (lf 139647641542782) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751733905) (lf 131956831510630) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 1008911876090232876) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492573) (lf 8117261024846317568014) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 138548129792044) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 1135039060378615872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002337) (lf 122056126218266) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122606218076311) (lf 139647305891884) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 954848888547016732) (lf 8523341871) (lf 8523341871)) (node (lf 8120999977) (lf 2023504) (lf 8120999977) (lf 8120999977)) (node (lf 3326251) (lf 8707655926492527198244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 1008922874092453972) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 1080959579355201576) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 8117261023746805940236) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 1035935126880305176) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1144050654123114616) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 1117018059967332396) (lf 16711852185) (lf 16711852185)) (node (lf 141304224719069) (lf 8707854072781503954958) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404369013426501156891) (lf 878297596123529256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261234) (lf 1116998270368809024) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 1080987070233313366) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303419248833) (lf 108862657576996) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15235080355) (lf 1116988374428614702) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 8264979100320919928860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639370194860933164) (lf 135802974240838) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522875) (lf 891809487940780080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 107212585435160) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 1026938375871692886) (lf 3288719375) (lf 3288719375)) (node (lf 16040714383) (lf 9298167911833444024360) (lf 16040714383) (lf 16040714383)) (node (lf 9298276040562678857908) (lf 8117306059743079727116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980840616371656237060) (lf 878300893853155356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 131951865495580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 7084387492795500675124) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 122055723565076) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33537051025429) (lf 1035935127954047016) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 131956831551590) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772442787) (lf 1117024664419237990) (lf 15772442787) (lf 15772442787)) (node (lf 3260685) (lf 108864268189756) (lf 3260685) (lf 3260685))) (node (node (lf 98967322140834) (lf 1035926879670681652) (lf 98967322140834) (lf 98967322140834)) (node (lf 1153027620231119024) (lf 1080987066340999196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 666607517010395144) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 9445795918614033694780) (lf 3260747) (lf 3260747)))) (node (node (node (lf 147337511018500) (lf 107215269789760) (lf 147337511018500) (lf 147337511018500)) (node (lf 8781505959783715618958) (lf 1117015862219309152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 954858784151683116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523849851) (lf 999876089399083020) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 1008898685172187176) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 8486511182484352008250) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445881518900173848766) (lf 891794095449096212) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121508719730843) (lf 116557561364524) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9150296715071022415900) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 1112511163147206668) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 122059079008326) (lf 3277083) (lf 3277083))) (node (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 9372080982320913285148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419363565) (lf 792708305771692040) (lf 141303419363565) (lf 141303419363565)) (node (lf 3539287) (lf 1153042459476590672) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 828759099802157192) (lf 1035933476740448320) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679499) (lf 1135039058096914462) (lf 1679499) (lf 1679499)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174410) (lf 83572212203544) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 864788446912512144) (lf 1135033559263707238) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 122609976631495) (lf 1144019866924613676) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 9530114062) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893333) (lf 1026927928028200990) (lf 10268893333) (lf 10268893333)) (node (lf 12416524441) (lf 1116988374764159022) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862863) (lf 9372081002112122585152) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358969537) (lf 738675005847797786) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218043535) (lf 878304193596047406) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 1116978477548273692) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 16577839214) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 8707709969688055742500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 1035944471856726100) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 8412553059507934543912) (lf 7449747535) (lf 7449747535)) (node (lf 7852564533) (lf 103363488743436) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 1116999920173121560) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 702645114417414168) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253227672) (lf 138554572242988) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224522429) (lf 693635711039127572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 120407194837147) (lf 878304193193394216) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 1135023663994601556) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922192) (lf 1135039062526099552) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 9482770506746634698944) (lf 129753378816036) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 55528357437477) (lf 1144009972192886830) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664571351088) (lf 9297996768450533867548) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 139104396091627) (lf 1153057309192093790) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 891809488611885104) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001325703) (lf 107212988088350) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449468943) (lf 131955758227542) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 9298185926231953539112) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 792710505600253964) (lf 974935) (lf 974935))) (node (node (lf 117108525670547) (lf 878307490923020316) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515699) (lf 756691608480841758) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9298023803242437673012) (lf 16846119067) (lf 16846119067)) (node (lf 115457101795695841518534718) (lf 738671707312914452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 139654084034686) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 1144052859924365436) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 129754989428796) (lf 3211535) (lf 3211535))) (node (node (lf 125356406538405) (lf 1116991672963498036) (lf 125356406538405) (lf 125356406538405)) (node (lf 581699) (lf 8486529180390187106332) (lf 581699) (lf 581699)) (node (lf 13503584176538449985582) (lf 693629114774667272) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211601) (lf 120952453726276) (lf 3211601) (lf 3211601)))) (node (node (node (lf 85771571798154) (lf 117660831580246) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416622125) (lf 1144037459983581280) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 1144009971319816236) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114833147) (lf 8191345237617185357836) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1116985076229275688) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 9298185936127558189114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841377) (lf 999880487445594132) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 121508719730829) (lf 123158389325868) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730676) (lf 6862945485923151052828) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1108016365720846534) (lf 135799618699284) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359007) (lf 14898937936) (lf 3359007) (lf 3359007))) (node (node (lf 3288670245) (lf 131953878720570) (lf 3288670245) (lf 3288670245)) (node (lf 4765294601) (lf 1080956280149180446) (lf 4765294601) (lf 4765294601)) (node (lf 140753663541484) (lf 846751501300236296) (lf 140753663541484) (lf 140753663541484)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p34417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166451d48a99152070c4588a8f019e358e27280591bb122a64548599116127ce00f80150de61bd42f485e30936424a4d3c6450c86184c330849314aa29944d38a530e1a1bfc5098a5d14ce0e842c686f30bc629624d3c64514aa070c3238a33003e19240ed801d002a12e407788ad00d222a606780591ba1153e330849305c20bf418e83231ac6153c25484b3142622b44f98a5300b20e2c1a0870d0e0e29745328a67023219fc3b786f30e9217a43df8d7b134d153e2498d6306460c7417e82e105be1984038854f115228cc50784ad146e016438687071486292c52781190cfe1dbc19e86f30e9227bc2f487bf07160d044d28d7b85020ed26b1c31706460c7417e82e105be198403888a1138a273425689cf00b21c3438389db13c6279c08c867f0ed60cf4379874f138217a42f187a9055a0e2c4cd89d703c6197416e454f803a0c5c19180ef0926007c00a854f0cba429406780691ac608040eb8d7a8ee31e843a3876d0229153e18e82e305c2124c037902b0ee2284c4f9854f03c6269c13c85e714b91dc6249902b062e19bc18e801f0ee2166450d85511b93075c2b84771802a0c8c03484ad092640ac2c990a5019e190400e831701de0bf417282e305c21984213807100de008485586230b06160440681ad1b921c343b8867f0bc62aaa6e4cdc912351dc638687070ee21a1455d502b8b26007418b832301de0b94170807100de40ac0d6907ca1570b8416f8071067a12b42498593214a033c32082fd05c601bc855877113ea153c53981e31352179c13c477185561c1c505811506821dc415e874b0f4942ae17082df00e20cf433084930de6178c2f689ff1366078c2a750a586460c741708661114a22d445684ad115e41ec38388b9118a19fc2f186f293e70b8416f807113e60cf4345868514ce1c04532507d802a22d449080cf00d2372602c8dc8a057007418b832301de00542c988b514b2033c24c8dd580d2257602c8dd3104f0ff46ea454f8c820aac19182fd07160d0416e87a90e9e1e7c15e82bb019e06f444f449380e225743308959214a25342a7894120fa1c1c32189650ce619fc16f82e105fa0c8c18b86f50de60cf444e89390a0e17a42f1893d055624d44aa838b0cba079c24989490952149c4a28901019e03dc08a82dd20561daa249c65d01f20b743d6874b0fea0fb4249454fa14a25344ac866100e2007c00a831d0ce6184c30c862f0c8a190c323864912a225844a289390dfe0aac4b283a10dea1bcc19e85070bd2178c49e895503f619ec32e854f05f603d424d894908ba209c24750a5802a4292854c1f70bce1612853c76f10621efa852c4b910c201a484d50a38c8619ca850c3a10cfe415437a49bf937e265c1108a0aa13f0de40c346278c4e0bea84ec67f0c59426e037806d01594156217842700e201bc010801f002a14ac82a81a2a13302b444750978ca60b526edc0ad10a937363dd83b49b9301c40378dc91bb6063c6e64275915e28dc53589cf07ce070c13a509581963b72849c1fb05f54246710908f82ba3b52846c3ed1df5422e3a58770a113149c0d6508794ee10bc2138a2720b21c3433190869f2f0ac47cb5087956619fc37886f3075a14aa842c2b10cc61a2c3165083a10606fc0de89d2a10726040e1896aa1030abc16842d5855e0b5283fc01f03b141f64b089410e1a253283dc8af11821c34452507994aa0f9c5195077802a41d60928068a02708dc11c8e649f2f1a2c8094e519f2e08fc7284df98e1a2aca6e5c06f1b96095c6fc507380de01b40585071847e168c2dc506f90961fba6f8c67f0de509d602c8df084e709cc1778274989706cc0fd4769903a1da2369c2b1066e186c17d42cf855e0b3a367c6d30c261b3a624c2b10d0a0cea61ec30b060a30f22bac2b1066915be33281f30aaa16021ecc56f0c2a15d21eac3d905c20f52623cc4b188e1c0c624506d85c20bbc10d4d159a2a356c3808d5ca0d719442b55069863e0872040c06d0101419e1e683c505f5203624c83f28e8b1d14406506580da10e4041506390261f2e41487caa0c30c6410e905f85de0f4282ec65f0925416e21b817b01010fd61f083f4a0b32adc53b8707144d415e15a81052029087e0f7858484330864171821ea0ab03fc07e852b085e00a2829c06f013941460fb85510b0126164c285911261413e017824300ee0a14826c75310761e6a825c06f01360274033806502160ea418f90148f1b20e43c650498abe16da823c31107a5411640e87fea08707cc0f885f08f2b1d143ca50418b4e10ca81fc7cf0f1320143c4503d89ae18b23c7c83b0f1d40ee12d808ca073023480fd01f0f1d40de26d8432a03700bc80d8076a06b169412c8224a06700dc0ff8563039140c618d83d6904f183c3f88841104d40be2d185b6a05b0b743cf902b90961ea2814c20f00cd409e3c688390ea14096020808c8e2f0eb433f87168ebb20e43ae502390721dca810c775203f20ec3af501d902e20143ac501b839240663aa878790521e1a80bc4e50c761a82404c80b1011123e22e848e8e2f198c29087170de9405633281ef05f5404e1d3833ca0230e9c3458338a01f115c050500d83a200a2805c38f077940260fb8586a00f355c2c68c6aa00b0c141858cdaa00707bc2c05001894a040c2624fff85fe0aac0e2835505753ff617f8341076d) (ReplayFast.packedGroup 6 0x10bc20f833f131e06f415d879f0f4a1d3c3a587ef0fd6298454d84fa94c3138c038806f0a8612d425781a5148e2984493865f08ba03ec24883fd08e142a61d681a2a10f20944fe90872113007424180f083530e7c0d141a5834a0bc40d4508784ea23d441289fd13be124c217841f00e201b48438e211d72056c7668a9b2112140a54dc4810b26166454d8a8b1b9315446e45087884e01c40368021002a03440658a47117a12ac1f9902b20f7055483bce4307fa3902815cf0f07fa3c42412c27500e201b4412818311ea3cf66b18dd19ba2058c6ecc1591c5d358e038806d20f520966b1827513fa277c249848520ee20946ec863f20562a2a412c49304ea27f46b19077003a03ac25a84ab1e7a12ac25a908720b220945534f3d94c229dc4ef842f084e007c4c781d7037a42842948ab70a123cf2850c663214141de4ef801d156618f46ec80eb096a12ac0938a770dfe1c3455b8a270cc60e841e990550dea1a2c1c24dd981920c04155807100de01b40c380e5067e22f415e80590f421d1c3b6811701ea03e407b8a61124e129c0d18a59073e41626e5c221136d358e13a89fd13be291c320849306020aac038806d003a358c8598ab30b262a9c54d86650aa2372430986191bb2060c0c380c901de41dc093833f057a1e943a587eb216a0f646e584af14ee1bfc3868ab7144e0e844f94dcb8cca109c010801514c20fcc22e90a90afe11dc4db85f907fa102c6e550b5803e075a6ecca4713be007447a80f101a213ac6ec4dc9803e3722859c49304ea358c325902aa163192c2e1856b215f188c3644a59875a296275ecebd02ba3bba856c7470eda045c02b9098a15729dc217842700e20c441e983a1073e2adc29789270a1a3d7478bc3291e2d429e32786cca14b193c33f86cca1271d343e15091853a02c2844c6c7131e420e11f8ed89bb301c40368dd8a0fb055473f507ba1223ae26ecd0911d893746038806d1c8e3b540aa8f1493fb09d424980151bb222f418a8dd100ce27f453b8599154e2a2c329902b15661c3437f8a27156e0a741d083d693fb09d42498dd9117a374400a80670042109c25783f320e6164c2cc8aa715362a2c33285510ca627f42b54dd184ea3742815c593154e2a6c2e18ddb8aa215aa6ecc015022201a46e84dd3a14e04626e8c06f00da42626bdc39b0669358e2cc8a8a954722a44db4a5980e201bc0859088949f0c4432a82af003e0ddc16882d3090628fe36785c303b122a6110898e904b178c2c98a9a84eb209413a8493104e122c2138021002a0fcc2c989d711522286330864514660b8c33948278cc2192418b8672904b09d424586610926109c010801d002a0adc45086730c8a191c41284b901de01a41f98d7b0b32209c45849fd8bf215fa412c01f056e198445086730c8a076c32386430c26124c4128a5913fa292c51d86ff1486293c1d086f30bc6163451f49fd892609d433088a10ce618bc32286430c8e007c15b81db14b2209420f842f09f6184c180848b003a166454786ff15260e8437a905501de22c484189fc952f178c45a49fd8556197c07c80cf057e3b8c3cf85390e9e27f2412c82514b316645354a13819e0452412c8250e1a16645474825883e10bc27d8a0f142e286c51581c309ca0f9c7d2460f8e9e209430749fd8fde123a4d8d06f0ed5269e4e6876c91430c8c18e82e305c209d432f848b0cc2124c2138021002a0fcc45084b3134e03e42c989b1143e28cc2cc8a1a93630164213801500420fcc17189fd1362284c5198a6f0e0e2a8a519c5510b05284e2cc8a930e0e29aa4feca970b0615442cc8a8693630b8c17082df06020aac0388a1314de1c3408c8a9f0ed619fc3a7833d0de61ea44fe85e9071626c40f182dc9427178c2c249a7914a41ec45787071172231433f86f30bc6164c45a48a184ea122c00a832300d20c7424982b70cc2007407784bd1142269a4e6c8410f41269e037806d1bb522b617282e100e201bc0d148a18042122c213801507e60b8418082ab0cbe03e44508a0f00b222b408c876b0e9e1ea416e839107160e3c52789ef122a14844aec68b0de922b60f281e3147e26948548a429143122c213801500420fcc413454f8e9e1ea416e42758cc2124c2138021003a005413a867306460c5c2a784b3095a03bc51989cd115a0fcc0348827819e25722a7c66104ea19cc2a78323063a0b84249801500d2209c2548a1314a61c343838a6514ba299c33f86f30bc6164c52c48278cc219cc18b832305ca0b84038806f003a03bc25e88a1139e28dc45780cf01ee01646e98827123522863308673064612f418b831d05ca0b84038806f134e358c4e288a10e0e03dc4f390891211358e00e86610ce60c5c19180ef063a0b94170807100de358c50788a5019e03dc02c8dd11221209e41381ac9ac700743308673062e0c8c07782e505c201c403787071bb203dc6b189152112293a6ecc5932149358e038806f01ee033c6b1892f00b237460d68dd3104f12644134d638cfe1bcc37a85271246164c2f18920934f0074077842f083e01c4037907b09f603dc4d38dd1019e358c515892b0e0e06b42938aba9ba3292c3868a0e934f278c38689c484eb124c322864904ea22a62cc89d284eb007c324864503b6191c3218493085e107c00e8015134e12b4258806909f603bc13a88a91af7)) (q (ReplayFast.packedGroup 6 0x4bc0668eb8832724c47ce867f0cc61964037806d0e920e241d383ab0f021bc4283851d0b36227449e893512020c3c4c282ad03261d3c3b5811900ae02b414f860483271dfc3d4819304ba0b723c0c6ef0a951d264988f9d0cfe198c32c8f1d0de61bd42f185e90a0e1474490830f130a166c038806f00da250449e893512022554156838b03ce0b743d487ab0e9e1d243b58781023204540c88057019204bc056818310b124c61d0899b1e3a166c498896b127924ae425882a855342541544921913a22d62c888b491831644490476f84422622154c27505522aac3858a22855309d4037806d132642ec4b088c114560a0c1548057015a224a154c30d1256198c32c81190ed61dbc2c885970e9e1d2454f8a8f0f521efc2f182a920a226ea85dc2750e16281e2cd8940876b224c3858874855301c41c681e3076a0b7419f82a9055a4044503499392e61c2c4c9509580de01b484a89892122219284ac3a1212a42ec44583a1212a42ec4cd8868a17701bc03690bb212226ca85dc06f052242e61eb82e304dd425684a806f00da005403480ab053a42cc4ac50b7819a358a859c59b04e942561d08f1d044221c27cec07100de14840d24f1d80e20ac4345833c9d7703ac49c88c914cb032c6b1498581f203dc48c41c1838225f40e082750e06265c13a8709038226144c9492b81f203dc5328a59125526160e089891d760e84331867f0de6178c0e0898504e93aee13a870f12e6070613a81c11b923aec517ca2f0e1e29fa75dc27503823aec2cd894c9dc71efc417c831105d3aee13a88250cfe1c3c5118e239282198c2c88597143e286c4f1c5e30aa2160417786f2838309d40e0859b13f9275e4eb8a7f0dfa29ea4ebc7090e062aea4cdc06f052635ea462c01f002a178c2f481fa915f29cc3848aaa838309d40e089e3003e0de41bb81d71336275c00e80eb152e231438188af1c46273a462c8c513ce388e06581bd1c452a5e472870311f9275e00e80eb0cc60e8433f86f313ae2a5c2c888f10bc623b24ebc9db0bc616444eb4a97837a164471180cb152e22e2711c07100da3b8c75d815d1c45266e13a81c113c60db44a6870312ca0e8433f899a93c701c4036801f114a425438487032166278c4b0893d12ca1b3c33f90b70b861b340c481d912a2193c4648939069e071478e49e3a12a1c2438190b3114a278c5038a0b074242ea4f1d0950e121c0c859801f21723e741d090bb11f20d3c85e83d10622075c4f181bd1e3942f614e88929e3b01c40368f1ca177198c367867f0b861bcc2f185910b2e2a0a7cec07100da007c47e8abb069e1b3c2e181d9152606fc78ecf9d1e3a057472950b980e201b40c350b7803a19fc366864d0c9e03ba859c431083e2abc55586cf0cfe173c84cc64b0d9926a611089a8a12b0f54539829d1101070613a81c10cd2131276ed08b1069070613a847b090612040e04dc98e061c1450b4d7b8bd209ca4cdc93d12b2259433186f30bd225ae1108934914b01c41588d7a906719fc365482380e201b476e8f1d02aa394a3c5c78b104620ca44fc989053a219216bc2af06220b4a0e0c42f083e01c403681c10302140416b88a512d6227c4cd88cc914b01c4624806d030201bc15782d305c20b9418881a310a623944fa8a1712360d1445248538e1e25ca16bc071083e10bc03681810a023124037801f10a60abc16b82d303b20b84172831103463724381870f145e288c33f90878b861b2a6e4c07111ca27d450b891b06b622960978f0c90a701c420f842f00da06042808c49003e075c429894d139e22bc47281bd215a4252429c01f03ae01c403681810e061c3c4298dc9210e271445288dd1337032c4cd4dc98cfe1abc6e489e6a10f0f543659087037a4262856c3610692236284cc06d1e6608ec71d508793b6279c2fc866307421bca4cdc07100da388475c815b1d99214e038806d03022274464893906c2032c76641c188da01b400f8a6109f21acc36381c1113a2534464870f12820ddc49c893103ae032c76482371c4107064cd90870d26007c466889f10a625ac0eb80cb1d923b3c76c81c10386168c2dc906307d1421e1bb89730e1e25f24cdc4310042007c4cd82af06ee0dc48438a170e0a29cc53f86630c5a426416a82e10de6178c1ec8558a133007c0ec85510b2229ba843c2af003e1c0c3878a2f13d6288c331862d210e0b540ec85510b22287a843c66305c21bcc2f489c1844226824cdc01f03ae27043878dc9138a0db44cd49c18b2e0f64535499b8e0637244e089db13ce198c1d086f30bd208844cd4dc9837a165c1ec88e911622a6e0658ec894c310bc20f8501104a27f41ba849293fb2534384896093c7273c38489e2917b27344164825904a29ec3858a16904b1c243878a2a892716442cb84930e1229ac6e48a6e89272a3c6e48a9e84eb01c4036801f092609d44fe89df05560c0441284e3210e298454d8a77117a120c27c818115660cfc31e870d144e0dac4c781d7140606f433d82bb0f461d2442186a50b6216cc1ec8a8a917b22f44ef801f003a291c07780cf131e075c0de8ec8953722f44ef82ab00e201bc036801d0a8613dc27a81a51566291c07789270c7a033c0c080f7067e0af485687a094c309d4843807100de01b45308181024a4262530c825216609d44fe89df156618f424983010556) (ReplayFast.packedGroup 6 0xe841e9425d80e2312408c889d115e0974147893512721c3c41189f4927327ac4d0822112e524d65518a029257192c84348c585de0b8410e425d82322274457825d085e107c00e88c509fa03c415488e511ba1c3c47a48c5913a0464457825d118a01bc03680ab111e2426440870f10e92316038806d003a060409280ee915f0c641d0829907a1227608c87a10fdf0a641ea47a1915e416212ec07100da097427c81868ce729cc3818aae84bb19340388c490232007c12e87a10cfe1b3436590890ce6280c4ef88f506962a9c2e18a8b0fde263a339c6630ce51e8608c87a120b2214e3308673864219ca3d0c11906321e843fbc6610ce51e8618c842f084e01c453b8a0313be23d455b834b154e0a641e8839f124e14bc286812f1e4d097632680711892046400e87f704ba03ac25590a107aa0a2c14c89bf0e0629ca12ec1190c9a1fdc18c80711892097433f87a113ea29cc14c83d1073a208e4d4897c8f430c643818aaf05320f441ce89be84bb19343fb807118921b2c12e8a970f42273c38189e68f4301c4624801f10461c0c5578a0b0b860d2c4cb81dd0f422a4a411c0711892007c4fa834b1045097608c83190cc60e8437983d1051617e412e47f7915e19fc36690890fee273c38789c48fef22bc33f86cb00e2312400f87f713ea239450b8341104729cc2e181dd14d61e844be47f780e2312400f870f10a6288c46e90ad0b86286c3f7c1dd0f4307144114493885e107c157864f062a0b4c36680e304eb039c27e419392561fba08cc27512121c3c38184930326046446287f7113a0c6c1d087a106f20f4a3d0c31b085e107c33190a1074219fc2558a590de60f5c3d084fd0bf21b22462c8c5115d2426249819304ea007c4a68a73121216442cb8a6f14d6154432585c303ae15b2484c1930232124c4848a73063610bc20f801f055e193c4988a4f06ee038c16884fd147d242613a8193129a124c457867f14e6198c2c8859714de278c53549018c9e0b52462ca230cfe388a457cdc9145d1f9e0b28e368edb007c0ec82d4892704643b682750326124c3f38901104a22bc4eb83a11e3a266c331831b085e109c038806f003e00541e981a3070a0abc17d81fb118a1bdc379852b0c4612642bf4901823e0aa23f3c8e50e1223e2154c2a91ac5124e3b68275032620944eb83a102320c6c45789fd00e201bc036818703060dd408f81a309261e86331842f084e184c30c86f513e614aa3b6c275032620944eb83a102320c6c217841f09f6120453083d28327046413a807100da1db43d0818309ee1f9c0c9859b12011f9e038806d03021f9c49a490192c21c2c4a047e7802a019c83987e70fef166c4ac47e7853a0dfc50387050e162aec3d3c3a71e391e86038806f0f4e069425784b50192038c09287a10c6a18dc4e447a1927a19642cd8945129224e4480845d01f60af43a387f1092210141fe8de4857b0aac038806d0f421f9c15e8475067e138c0c347a7895e12d4038806d0a86061c0c1833f0192038c08f812521361e9c2cd89448f4f166c31a893d129224e448482ab0fee0af43a6c74d0f4d24f618683051271248615582bc9213141c32c848f01f601c4037885d03460e7c2cd89208edb09d43b688b58b3623223b6c76d023209d448481251269227e331867f0de11d3e07d865900e201bc31a845d08ea1f943a787ef0922227c45a8f0f07f63c4a49ad09b0b362182490c901128214843828964921301c40378d630a86069414f859b12011db608c90b30eda232245ac0fb031e123a44fce9f07f63a723b6c021095e109c00a83f300da41ec3b6476f87f639123b6c4af0e93109c00a802107e601c481542a9819201c40368dd083830564787419380e201b41ba8180823309d40c9889d04ea046437e859b12c1046645a8119117201bc036909110a9046645a876d1262046402b81c111da01c4037806d0ede0aa42a180ad034a21b4065829f10b90aa60e088b511da04643b7876d12620aa453287488edf015c037806d015a2162154c2a902311db608c88b50382007447680ed055311b402c82a8823309d418788b5038200743b688ed0232032407580ed022e0ddc18884a707a60e7c4c24119916a24c408c801500d2373a08cc1c1116a09d4187876d11da064c038806f0ede0e7c0d180f502311dbe187842f084e1dbc46a80cf11c213cc25385330a951dbe065890901ee04623b6c275116a07043b687470f42248431a846d061e007447680ed126211b400e80ed00e201bc49a8543034a227c46a876f1211227e15580cf057a0cfc45283d5215a227a49ac46d0e920aac53280cf11920afc0de88cc91db13dc4764931855e0ddc188864f05a5248685982a891db01c4036909e855322d40e0807100da00744a284f312b20aa452781871d7523063328a32916b064c13a8a070e0a22762cd89648f5301c4036801d01da03bc1bd81868eff01b403881830e0a3cf447e476f819a0a7a154c89d003a0de41bb8eba832709d40e0819305511d264e490b711a9064e0c9806f00da00544458069015909764ff876f1365064e7ce867f0cc600740c9854309ee13cc37a86f101da0e9c1d585e304ba22d4460829f0e92236406689ee8e931d2406689a5044225da3a4c59111d90a7e038806f1d163b5c0c78eb884bb00740768071113a24f448088c9128a))) (q (q (ReplayFast.packedGroup 6 0x25ce1d0872307ad25ae217842720aa0e842944965895e14ca4b0c88f0dfa225a495c06f073a42e2493c2e307ad0cae156812f0655248e156832a922b0b9417081a2917301c403788b8921b0184055484b87160e4448687a7125d212642588489223209451348fd899a063c09a48ed85e20f5a46ac7b100ed1f2641d87c88f4701c403787a291730e7c1eb82e5034522a605c807510fb04d481187508f87120c27e47b18eb61ee43e847a3875209bc17a81a28f03200441c87dc8eff1f0c3e288468e970494032447790621e8a168c0cf12410af642587b0853f0ea4137425d85a2097408c807100de01b415e8543034a1ea414f874b10b90a7e12e82bd09ee150c08c82d10f0224d423b877f09c60a7c47088dd07ce1c1447488fd0b8619fc3d383d9125607541be478185320f543638606853f01c403781a5003a0a7c48a83e7123a170c3c083d90c0e0adc068820f01e23b4c2068dce853f01b403787a9053e0f9c43c47a9853602c23a7c07100de01b47248e2f031e387214fc29f1476170c303829b10f10a7e49a877f003a0a7c06480ed01e21d3c25782b70f0241e214fc29f01a21e044b588848f03170c1ec860703aa0a6c436477f80e201bc0d2801d148e23d4493874b07ce2a2c2e183d903aa03c4454474b92ca3daa15ec11905a224d415e896b111d1d260ae8ebe857b0464168847704ba007415e830b060a1d24476829907aa0ddc07882a911a91d264b58874857b11dc168825d0232007415e84af0e9223b418c829901da0f5c154839d073623423a4c25d057a12bc333847700e201b43d482a9030623743bf867f0a3a1bd43c0889e857b11dc08c82d1126a00744b582bd0e961dc414c83d506ee25823a3c07106e2312215ec11904ba0b4423b8935098225ac213801500420fcc038806f00da23b40c3818306e6047c15e891103460ea445c87050e9227044f542bd884e005401083f310fa248c07d806d00e2060c064818706f6196450789c50c6a117415e87470fe2123c28888b892d70a6c8394911884e005401083f3124624424b2c07100de253674e818f1e1d234646888d904422332491c705117124060ae8ddc8e97109c00a802107e61d2a45cc8b90e971d2c85885fe917342c42ca8a92913b09fc434474b8cc6178c10f45ff8b1e1654541447784ba13cc2a5825d094e109c00a802107e613cc25a864d02320b4449a843100de01b423b85ff0e9619fc366889d0162223c2ca8884913b198c00f8015053617e40328df120da07741bd82c712a91d2e08c82d104ba129c2138935085e14cc456874b05320a6c3b8c875111e1c1444b474b80de01b4058888f112e1c1444e88748bff00842138431002a0fcc364861b0c4619fc2ff474992e61c144c745ff8c0e17fc14785f50ce707bc2c144778b861b2430385ff0c3619fc14789650be90b4612e811900e201b41688a2308ee12cc32684b509e6129c55388b914ba0c3c38280f9155e19fc366833f0e920dec4ed86370306032433947498e2e248c3d389ff11e204bc253874888ef046412e807100de0074521847709c6150c27b81a511e2248c3a580c901da12e42578aa70e9e29723a5c07100de06944918a43084e01b40108015053e033406888b913b60c7c257890107e6075483b8a8702aa0f9c787447780e201b44a68183129a046412e82d114460324521807100da061c3d4833f06f612e425789db154e297417f864112421964382845d057a1e9455787470e961c5c3f887eb12461dc41fe8476929b046412e82d11446109c0388021003a005447882a901da12e42578aa707e61c1455787a70e2e27fc491812f20550b46168896b129a0f524b5ca4311da23c4038806f003a0ddc07889db01a20aa42a181a5053e248a168c8ed11e2007425a84f312ee12d427988ed11e210c420f801d0d9e0b444b5497d873a2422168c2d10b9d25de1bb896b81d60aa24b2c1ef14652586078895585522162454c07100de069452389df124e034414f42d18c960c64157837703aa0b423b8c0fb08ba1242339c7711241097608c88a904ba24d4411425d9152046418c825d0c961fdc55386730862109c0378021002a198c33f83a10dea37c448485f103de2034519490983d60a2c137425d84ba22a408c8377003e077418c8909042e253614b888a927b198485149098862109c17782f703d607bc2f88df10ce6428c55348a984ba22a41bb811905320c6400f89090b86077449cc21705de0f5a484c11911520a6430348a9823222a449e82ef05c2242449c4949893214aa49ec949023224d43d0867f0cc61bcc08c89350f42178c454893d0b86181a4a4c1191152242614d8908927b24f43878a1b0b12287a49eca6b0b1229ba49cc1191152097400f82170c0e1b1c2e181dd06f60b1c15488e50e1e2372454c119126a01bc49e87a1092626dc3d388a91271251623d862c9283192c2e186c8927b046449a825d06320a641b68a03131e0f5c1ce8dca913b0e7c1eb4493875617a40f5827884bb0974413811904ba0abc189864f05a6227433f84930d9a120c2624939940627ac38789f4913b227408c825d055e0c4c32782d103aa01c46248431083e173c365867f0ce6209c41190ab1405097608c825d126b198419090a2915f0eac2f8482394e62a9c3878a2284bb097408c8a73154e1c3c3398a230632) (ReplayFast.packedGroup 6 0x43a874c64d0d99436686c90e28113002c04450c3806a430a869c03521a5439e0248064a1cb1b9c29450e38172056409a50e18d1e0ce286fc2fb021304140848028a1bb1ddc3b0808aa1b7024480f8224a1b31dcc85650d7802e019286ac1b10449434e2af90aca06f114c81b50d1809200a2867c4ab07e5433624c83f0a1971e3c2d182570faa004c11250c98b461f52863c417010143163d6880ea17f42fc11250c38b6e418c85650c18f5a203c82450bf8f2e1f6a85ec03b207542ee12f8224a17313243ed50b7836600a209bc4cb026d42ce0b1802d00f542b623783e88adb15442b650ab8092019a54fc4cb153d428e05e814a9063133441850a18076022a84fc44f07e5425601d808ca123096463d508f88a2013c050508980ee0004046508784ae089a83dc68b074e0cda825c25b204940060c788fd0012022a7fec5a104b6177a519c00b0121082e105821305f5289e228804f013521f6046800b0449210612b9024907f095c046483b8086412a41cc667200120c6016887c8edb0c443b6481988a628ca406c22d2025202e0aa908e8cd7113440643e987ba0fa2246c65f0919123e32f848e8cb3196433544918cbe124236ec65b0db91b6632d86d88dbf196c36f46db8cb61b6a15dc2ab05750afe15582be8fd30e2c7fe47c58562289a3dbc7c50f6d1eae41887aa8f7320c43f447978f721e5a3bdc7b90ef51d963dc87648fab20ec3ea47f590161fd23f5c80b0fd51df6405877c9003210441f47ad90721eb23ecc83910311f5e41c8800882b1f5c20a47d58faa10523e9c7d908291eb63e9841485bb1eb416e47ab8f560b72828c07100de0692812c445204919ce33286729be3198c6f84c3d861a30f2807c66520a1087e332821e829b01c40a6414980e205220a7c071029d0546038815087f30f841fc43f187c20fc204cc06f01314026037900e814301bc05046f18cc61bc219ec2b106790cee158833a8df3198c37c46f38cc61bca0a5c071029511ae1f1846a810b01b4042407f80da01fa37bc6630ded031e15a80c685a70abc16945838cca160a801c6652011161e33285868aff19942bf4fff8c7e3ffa315c6652005160633285808b0b19942c243f787c20fda1f9c3e107e515661f2855883730acc0dc409f80de027a04dc06f0135020e0368082894b199c252409d88ae0272310c6210c55416e393893490970e3c42541198df6046240ec06d20b5200e40e880290fb055405c887d00f541e62be81faa0db113c2194f3189a63cc24a4c44d1291416620b842309f941561308c4a903f098417d4805900a207a40bc5a3047e205a808c6d70bbd01160229010a05708fc03b5011808e0bea04ec06f009a09ac04e4fd3879e0c447cec31b01d53cf60ca82fa9e6313443164f27830e2b1278ece4502b63c4a75dc2271d331e543bc47af85ba1f143d7477590761dd274bcf7d02be3c4a747c02301dd3a2671f8f5b02ba3c323a9c83b0ea5388e1f184329bf33f3434b8fd29bbb37740af81651d11377674781571d2d27be03889ee9ba30ac48084dcf943228c43818a288fff1ffc40e87cc9b971a2437a4c7398e2315c3818c729b934134143433985620e9419c4d639ac6059c0af8e2e9ac7391c0ad8f1492d324cc4ba828112d12aee59d8b330e062cda55bc2b106712abe15b80ee8f87150c3e14aab8272003c1144aa381fe0ea40d1478390161e0a414c7fb0fbd1d9e4148766953f02e409c47738ee620e43e347f390621fca54bc1eb04e10cde158833694ef0c8c17d4a738086028c8294a6f8086028c0334a658a9214022d6c5af0b5a18b2530c01903b12976254873c94b3156c15b81dc949f08cc2dc4a43804a10ca519c6ef0a5d28be30a86230da128ae37385f2944f1a1419b4a2387ca18b250fc4db0a5d285e18d83ce941f14e42774a0b858a03ba503c78d101d280e09182fa93ff1cb41ea475b8f721d6a4fec79b050d1fee41d87fa93eb010c05a49f380da010c051809a93df02f426d814a93d7199c331853293cf106c20b89e38cce198c294462b85d618ac2c049df842201a2454c15511511dde40e877693b717ec2f949d7893214a2356c6ad0d7218b24e7c04907e9272613785f4938b07fc82749b7936e01da4e0c419083e26fe15a82b3005126ee03a89b7a03a16e24d4c6710e8526963a185e90e791e76402879c902f00b403d901d0b6d14c640288168a5b14c4211852c92bb198c1d3895c8deb198c37a49a18d0a1b2a4cdc3210439265e15780e3062a0b4a4c9c071066b0ac419a498f8e7612cc39f49118362406a412c911104a37e453b4985885e107c24185028fb71f6c20a47e38eb61ee43f14335874a0cd24b0c06f12f924264478709110122e616382188f4710c4213806f0f4641cc45c89090e6e2584139839d12ef09bc0fb85ee92c301bc74c8431084e17cc4bb4909a0e63d4c495890907ae0e6c434887104422192484c7a320e622e418e8961112522e63d383a11f3a22e442e47a380de01b4058806f1d3201c478587a3031e3d340d487a7074222e60388f0b00da38f400f806f10e20ca40978f4310b20dd44328221046e21a4798890903ad1e8e0378e9900e221740d288b90f4606a4373897790d2097c7a848118ebe20ec408425d8df6097224dc07100de0e7c08581a2835310bc038842700de14bc294849b0351)) (q (ReplayFast.packedGroup 6 0x17328d5c4cf0c1710d48e04479886a46aa239c4790c1611ca509c3031425123e07d848e8237139431d84788227046c16d8112a4db0c1432c513d80a244f2935c2f5043949a6030831f0255499e8008750a4cb133c2268528a4c73a3c0ee5261853a0f5292fc45d08e941b61f0906ca4bb0a6c303525b853a488a92cc04f08a20fca92bc31b07a5495625783f2a4a72b64928cad50b2e2b0a521ca43029d493e45e82bea49b1e34111524b86862c92850c18f2141492656783e715a9491e36386c50ad548e60be80f2992718d432c4c8b89e619343644c838a420eb437b4b95886e05fc0424b9385de07bc1eb829d00cd0d6e1ad8361069e335a5c8cb9319022e441a08b9499032e4c1a2834b19052e4e5c98c8106ae322a644d239193a32241a08c92a47348e4645834d190548e61a3835919010406073923881fb040407e8028a48b00c403b524388820232918ce012462380a920c6bf09fd4006811875d0892400215cc1ff0572073291fc5f7238948f60838028a477199433185f4a473195416a52378cee4774350923590022132919c509091d48c620584051fb138062038401081a3802917c42d083617dc2e5522d8e9a211a915c59117d134062c88d00a4530af441e52278cca198c2f752258172055c810d129204223f28c9c0f301da0abc8c95223a44631ac2cc8d50a447166c2ca8c5aa443168421f87ac93b71b9c4ed4519831a122c28c521f899613ba90ec49d2029486e02483f2a433132421e87d48a0b12a41f944ff89fe106c2825217875209c2044c23304ae0a1c3cd87990f1e1d74044917ea42b019403381eb0251484e36b8516a42305fc040520f8d3a13c2871c4cb21c548363ff84f0a4170ca43ed8797044d1f8e3f1845aa413048c161c2c301d5481e2d18228a40b00b40b18074a40700c403a520182ea02128ffc06500ce03fc10550c7a18e29ca8fec45720a5459e21c9166a3f7115c53951f980d247de25883f28bab209c0eb45cd8b9a10742ea51f58bce07dc2c051f383d6085a8f8c4db02991a0e01489bf03e20bea340c6810d0610ca8f7c095035547b61cb86daa3d700640ee51e984b2089a8f3c02f0ac240728f2c67d1245478e31d84eb0d4147861ba83d2a3bf013c2289052a3bb19dc36d51db8c760c241ac82d0a3b33da48ebc6971ed9475602483f3095e01928e9c715075617a46f84edd8c6a045476e8658a3a31c041c883b8a39f178c37b51cd871e0ee28e5c37b132d47263278996867304f419c51c78e160c2c32c8ee3077147162d385d0a32b19fc37a4a0f8992283a045c18f099a465404551c3899e114c21951c18a9246aa8dfc25f0ebe40928dec46b224546ee3d6880f0b7145ae8b590a2a37310b42e751b7885a13f28dac17b010946ce23d8481224546c626d91af82da428a872c45321c944862ea85cf0d0244828d6c6e70a5946ae35d84faa3531f140a851a788aa14aa80ec5b7203a01da8d2c4cb0fa9468e0168076a3430a14047875d0f31277e09189de99a3002c8bf4c37986e166c668519f8f221e1c819519d802e01a28cdc4db03554666054807ea32f169c2f951958eca1f6a4f7c19b13dd07260d881c8a32702ec17d5191866e1a34219518f8ab61a4c2e94ab78d0a2ada824c2332091445e2219116a18308cc860518d833e026a8c5c5510c5946262d18233218a16da3d7c7af106d461e01b856507d1461624e83f28f87133c0bd87c2a30727cc1d48a72a303096c047517f8b4608cc112517d84ae45ee2d18224a26b053c89a814a9077114402483f510760fca8bcc0490cd70f84335503b889640ea8bbc5f707a945d621b8175010145ce12f9024a2e30bd4138516f8fae1fe22f5c4cf0932150c1fc85eb0a5145b634583a70de545ae1d2814ea2d3200434f51678152020a86dc25f21b545968228414a2c707cc2aa81b8a2c3150c27d41298252048417d515f888e1eb2824c5a32091207e04d881f20a54576235862ca2b70c54169515987ce2872135c26b04da0bea23fc47f2245455e0cf81a105f5207e1d4881ea2ab010c0539028a2a702f40a751518866053c3468336a29f074c014514d8a9213ea505c1271415452e24e82faa293115c04d51478096013417d4f3d83323cf28a2c01903b5047e093811f05f5450e80f808ea25f0f84897514180ca01a410780b0a27f047417d513d80a60bea89dc0bd090604940765139892a11aa243c4350d82121c28151378b4e40de0389036a26b0e943e25133a22218b2898c439010944be2d3906ca25b1ec485647578ed21d5a895c24300ed44a6224818f011d449e0e78028a24b03ac32a80ec922307fc48851238b5644862d4862ca21b00c412b910d2049447e05c815511f944760eb81d90ad20b4a05bc023016e075c15b80d2a23708dc85dc5a5036242ea88cc5951715445e2d287d4a22b125c2355113892e444605f846aa21f008c0ec510d8ebe442e3a99109846201da882c4350ad2159c882510789ba18b2711c6c10d5e3cc4711862ca20b3cc428084fd0d5e2512881c6bb0b9521f63ac87510f2a1d7443e510180160232813c02f036201ec8139034a1ff1d7c3a98078a1fb1d4403d50fb874e1a2c37c50f98aa2160287bc7870eaa01ea87ac5a721e717e42e750bd889642f2878c777082943be2ad85cea1db128c08747d18fa21d6c03a50eb893a) (q (ReplayFast.packedGroup 6 0x1c403785ff0cfa1eec15e884923ca4aec36d85070bae4b6c4d686d9123a0ea413c81ac8db30b6c547850d025e29ac47492b925a10e6679781a9143609ec1cc87bb109201c416d8a8f189227e41c587ef25c2152453586d90f4f2a4c38a8a868db31fbc37d92bb0a0e1434828891c83530b6c54787ef0e5e1c645358a930db2126c0d4891d0a1a3d7236cc7ef00da01bc1e58f068bff0e2c16d8a8f0fde1bec1dc830b15161c9c543439980e20b6c5478c4913f21fbc37d838b076e0c1c18589511516416c543403f85b62a3c3f786fb0e5e1c6424d8a6b152624741ca803e85b71fbc16d839914361c8c543439985b61fbc1cc871b150d0e6616d87a713f20e2c1a391c715150e5e417865885b72a4c1cb8a1b07221fbc37d806d00de0e6416d85ff0db20edc13d8f068db31fbc37d87bf105e2a1c3988a8b0c6219622ffc30b06122a2c25c88b087330d744c042db8fde0e5c349873d14d6286c54986770df60e6416d8309116212dc2588a3b14aa405c919906f10790e661cc83971436474454943998fde0e5c349873d14d62a4c50d83910f760e644248a3b259612a42848a5487332a4c1cb8a1b072219dc3f786fb0f761ef442488012596405c286833f068e24744c989f8872f2a4c32d87ef0df60e644d683970bfe0bf418e831b06220c644568a8b1162274c4a8891d0c62196415581e301ee1eba1ccca930cee1fbc37d807100de25841ce8951110a1ccc1498a8b04e609bc318830d0bae0bd432c882b10921b6c36c83990a0e4b1a442c39d084e0a4444244278862109c037897704e517fe5498a87072e19dc34987ef0df601c403787370e6629ac54586310bfe254418686591056212436e85070a1a142448e8a55073e042c0d645ff8fde1ccc54586fb05321e8c12c91ed109e20bc32c830f11622a0c0f785fe9507087403088848fdf10c400a8427003a01bc72d811904ba2a3c3f78a930e021bf437f8a1b151629ac4be8319104e12e425984ad135a274c3fb88b1147603bc52a83f30c2a033c3398a830bea176484647ef9cb604643f7831907420f5c72d81190fde0a5c44247ef8f4e1fbc72d825d151e286c3858a8b104e0dfa3f7ce5b023201bc7d889f90fde2a4c543849325b626b23f7ce5b04ba2a3c08c8701150e1fbc50d4fb184ba2a3c3d388a515261c0450d4f2f80da01bc783c0b11109374e07b83091ba6473272dce5b13013b8e0d890189d0f12dc0754e5b8862107c038806d1d0e174c7838e5b1e5e26b411089f90e8e3124342833d13a60cfc1b682e10712286c49e82ff15160edc31b8ee29e5f3a1c20f84310b9e01b47838e5b1ea60a544424e5b846208b472d4f078862107c74385d30b9e007c03781dd03b2209c3a38a8b13f208844d6828f04e6179c2ff4e8780e201b400f92e31f6207740ec92e51d0e3cbc118823b1ea63f5c1638f0702aa2214474828d06de26b411089f8a5cb01b411f8e4ea5c708dc11c8e869f6301b47d8823f1cb54b561d1826ea5a3260496a92d0a5c301c4036818711d20d14744477f861618c41a3867b07721dfc34f52df86224b763279080a5a301b400f81dd1c76007c4c081dd25a14b6e1108980a5b3038c0c052d780e201bc749ce9b06523a4a96ac23700da4b4e11c8e4a954701c40378aa2a5a308fc79f526d8c6e49b2967c20f03b14b361d586f6a5971c0433b86dca5930e8c2f94ee39dc649b2963c1ad1239408e3c69023044e088c209800f02714b1632c86a12587200441651438896450c85d529188964a42960c8050fc2116a80cc0772032072a8e3c631238d126e038806f034a10bc213849b0e5e1c6429452bf8d7e140213cc2f504f14af61638182a57719f436e52b980e201b41bd84f7030d4ade2fc91c48f570c4c32981d505a900fe33e850d0db900f601e803f0f554ad61cf83d2a5670c5c16952b1862e19248404a7b8862107c2e84a378caa03a416b48e191c229ec2758a36a55f01c4036818094971b1c2e848f9801a0232470c8e109ce13a452548e191c2139447c49bb8b4626ea48cc5090a1a2462956c883110200a2826c287209a01ea944c64510a5201e3b288069d33132c19492891d3247a2955c2c10422075a7e7c285060e0a1a738cfcf048e39c2954c1b1206944ae017912aa217442c3ef46c58d8a18b2953c49d0afa0bea850c44921414a9618c83d6a3d316948f452a385ea0852950c0b523bd4a7e12b8284a53b162457f42cf862a0b3a93ec04f0fc249f440284130bb54a6e22690cca5234a44046526589324992414c82909dd4a662158028a52f09a48ef51fd84d247f294ace7104763f3a949c32312794a463b188050bbd4a3e00c856f07e920863cb8820a51b15442bf528b8eb21e5488d4411882e020a207c02f045308dc03b4011881e0044208928906521de43ca8228a5130ca40af8138a50f0b1c0eb49ef82de27ba942c2090366075a941c0bb023a03ba940c5690ace18b293fc7e3240949f622887e10fba20143eb85170a26063424580a107f209542bb85e0a4f714dc21e845aa373106c8dc5279887e116a521c07109be0cc45215277909e1b723e9c1d903be06d4164862c882b168c11e8329082a1f4c3bb87950272003c903521588720202539ca732307460c90a5275886a10b42df8502a4e7092c03b527189b6127c062846aa4df013c33551c18d7a) (ReplayFast.packedGroup 6 0x49060be9240935b101c4d68f48a41f11bc264920ea69b02ec9a649ad880e26b47c053819e7a423a993d3270eb12446121856312214dfe1f281b500514df615780ee935b4df44d651ad8a8e46b29bec03124e64c7698e8758a6f70ff47f953798b2e2f829bbc64b0ae54dd60928d6aa6e70c4417d537182aa3b6286cc4cb21b14dbe8ef81f714e54db6005917aa5bf111c96f51e9865247a29b5c00f217d4da624282cd01dd3b7607b8edca6cf08b47d65365858a03ca9b1c3d9169d4d8633386630a594d7e37a85f4a6bb17fc169864f09fd4d6e1ce83d0a6b30e7413853578816379a9aac3b31f094d4e39b83d4a1830f742d190c0a377092434e91baa6a30e8437b534b88fa4d2a6b5c4831ad54d3e2be83f8a69b02f40d3534b817e3c322f5c3e10bd5293e2d18a4e9bd714dc6f5534989320fe29a3c2490d3a16842dc53458dd61a422f5c5eb23854d0e01181dca2a705b48a95329a63e1f3a091c123265145c61789170a6831e348bf4ebb818e18a42b541339d7604ca99fc0c100514cf615782b303b54cee0519339886e020a99bc17900fd4cd62cb8b5a96af16445ab5333823a02ec07653318af21772997c21104120bea996c16f029d4cae07f82faa6530b140755305820a4c1286ac5a304724352993c8050bb922f645e926ca64b132c0af8414a6470e8c13845dd8b4a1772988c5270e7948e610893109b6f008c0eb4d6b858e48e20d0c1a11acf09b484749ad935a4c8c9758d671ad60ffc6db4d6788120fec6b352eb88a24baa991c9ad0cca199c02183f72643101c1fe8db6a63f14c481750f788aa066c87b8150a05f08cc8175303880e4c0a98ec531209126b64d684071b294c6e1fe8db4a63314cc257852ea37716848dd530f848a168c9875317824a02f40b780eca62b05dc2a49240a6270b040eb530fa61e485a988c2c503ad4c3e50390d4a61b1b5c68c530b817a05b40765309817a05bc075530782ea4bfe26a814ca5f7152497d51d189b6474290bc565048a16da539ca27242e477a2eec2590bb926b6539843b08a2115420393031c16028c4d683dd07fa3efc7f88fef0abe462426684c91e5205d47f64a73a5fe29ca982c3a50286069a539c407260629cc705c3fd0816382a981c3fd1ce529ce02180a314e54bfe97f883b25f14bfe97f92f8a603102c6e152ff880e028c72252f988164be297ed2fb0d6e3cc297dc50109fe120479852f9880e379a97bc1611da54bd60378043137d202e40592f502c63c5297ac80b1d714bce15782b303b94bc610682c503bd4bbe0b38f7ca31b062c8e881868097012c8c652ed883610b42e8481f809a207a975c6650cce013c1fc5275886a173493a85d29d9b4bac0b381631d994bae7ad81611da9084e109806a9c3714dc29e8e1aa5d31b1c2e652e78a42149c25f4f8f8a6e14f47c752e58cca0fe2109c0a723be0994513845111d2010c10983f507e618840859014a5c70f84021806f137e20ea970c4350b9610b427d4b65882e2d92515c5fd08aa09a42d38a2aa5bf13343d6515f899216948af52db841a4782795c4cb09923caa968c2af05620e12965c2b50562053a963c10501fe03aa784cf3b02ba3c2287bc017013540ce018824321ee40ca95dc0bd02de0b1c07852b989be441a957c75323f148ce20d9211885a174a8fcc7df24f547be24b862ca3cf009c0eb51e588aa02828f0c2c103bd474605e8150a397105c21285d2a3930e6c3e251b58ca642028d0c6130c4615c28c1d14307f1458623d8502a287199c08582faa2770dfc09e8386a023111c80851398c9615c2896c55b0d261732876c2c703bd0ae601982b88117112404550d9806a4362865c233219542262209088a1c3097c8a14e99845e3a623bfc70b0efd320621b920086b70d6c64050c7809247e276ec30f1db942de12891e6a04f08c481345eb889a17aa470c15311c100460098010a15b0c448f0508d875247ba80cc05121d93f5e01a90ac9f630e5495d4f2f886e484278bc39523c93c3626b91388f8710dc3e14a9f82b22a7a783c45503420eac0504e89886e46d251bc375146d396e1bb92de82030c540804cd18c9e472a5b2c4250ba12cee5b18b3b0e162d92525c43514952a4e3608570951f05c489d4a8b81fe06aa50dc6c714352a1e3ca9206950708dc85f42c38a72484a093c127058529ae329856a94ab04948a048af915e17ba315c5510c5528ee018912d2409288e2679160943713540bb850293f304a403449d3806244224d6c0430102431c20b918293271f743ae87df0f1e095c668883e8f231e1c3c8498181b600a24bbc3e31445258629086f4828f051c8704951829a054405e818a923b13248af48e98086029c8fe48b184ae4682456c0bd029122161f08053216d213e2b5843509111fbe0388f168f5f3c340c78f5c8f4f19ec350476d8c7e24820d4c63903511d1e038806d0db7358c74446d98a16123a2ffc65501ce456a1ccc0e3255d0b6e2d9869e84f31954073876c835b071415d41a98b6619ec1a8869e807f01c43f786fb05b62a3c0d4833f189227e44c0834306920d3c50d89d311d21ca401f8a3723922a2c4278a3b116220bc1878c92807f01c416d8a8f03520cfc624803f13f106a616d8a8f0fde1e9c3f782db151e0e6435e81a913f21d1c96841a98352286c1c887ef05b62a3c1cc86bd0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fb2846c0ff211936566c78d94972707e45c9515180e2454293ec44724f91f4e99e87d2999f333c9668d40a04302e40ac90208f331e6414249db88a6276a7dac23f04623ed2a24c4071eb1511e20b90cea88b503c2acc0a320c906d60da857b0ab1510e457826ea883096c4e2518188964602807c5e7201d50fe178826ea87b17bc139543b8bd250e61d586f2a15f192c8578572a86f005c033428f851e2a5a68bcd152866345aa1ac3a904ed50ce38294329a2f1bf468b54338e16357aa18c6ff1a19343e37e87031a1d4d6e145831926b550be64c8cbf0e0233028d3c031234e01ea3e8c0310fa20fa2a16d42928573db42b08e54a853157c2b18e58996732cc2c78cb6a3e70a3c8f9532d89be4cb2454c02d1151299635d8a64a41f0594907542788a617d42f886e70c0d44061258257220150968bc80aca84746348f8542189ae136421684530dce17dc91f85cf0bde1ad48c5541f8d7a48faa0ec1730109479602191e48aab07cc2aa8582976b1ccc3fb42bf8606033c15f4b9196ca17ca1adcb9106b62ed45d7834317612ed61aa8349176938c616381dc9c4b39a471281591c612ce637e8b38a8374e945a645598b5215629c7c23f271d147e82983a901350ede14183b68a37147c28d8432a67f0764189932f008a4cfa95fc4350d7648fa03ac15d00e9041e2338107018d2aae2a492be8f2f1dec3cb8aaa9b5f363c6d7541987420e6c3485417809e11441fa41358eea04d2a0ac5770bb9504e0029034a82308c49c7540d80de50328e1c5a7086a470aa07c0a7135950361f0804f137d42263ef87dd0ea61d7484449f5905a196237cc6f90e71027e22b900913ea027aa05c13f030d4c3e12b930e85670bac16f82b3055e08740eb540980da43429ffc17d27fd466e17482ed05620ad40a4919b2595501e11d938e9b1f101c6c75405886a44ba868c2b3056a0f8486850f789b643daa01cbc5069a2ed29bec12526f9500631e87a6a7ff1b1c96850b3847642ca910c00d24414ff6027845125d6081c10693fca65b02f4198932ca7fb455c72153fb8ca618b29fcc3ad211d4fde08f8e8ea7eb101c6f2421f843e4a342b781d8a7cf02f40c353e38846140a9aec31526b94f5e29784a70a6547fe0cd80a0a34f4f8c3aa515589b6066c8d34f778bfa3c462a486bb086a4b848d985ca8c4310d43104e4381420a3404d4265880a10041324a83a7ae13fa474c4db0336052a132c0a71bcd084e05e932c814f455405392eb1b2610046cb80a7814e23a41098f6e814f029c1098d8e814f099402180a70e9520ee2008f668b0b16940d88a8284cb09941098f3484cb029c132883b04263d92132ce4322ce084c7b68e430af20fac8b383d90086029c2b093e70086029c474826104ca16140948d49051e018a721ce430426029c78893f523be39aa788ce430802084c7364e43814e390c788883b1e6d3c462008f391c8708dc78880a7107647fc7214f11814e20ec02191ff27ea414c04c8455031a3b447bb883127ee3c428ffc4011c8a010c05393f50132063482984551da63dfc8ff819910623c4a9fac0a70086098413293f4a7ef06648ff53f5825201929f9c239047e39527d0c4011f414fc64b681c313054fbe11d82371f314fb6017802d1dbd4fae11c81c8a7d3101c1fe8fa8a6f7101c9bd4ff1880e0ff47f8404b88aa012a9f3c41120a544e61f284190856174489c85cea7cb18740dc53e38f960fa29f0ccb3184e164465b53df8ba217342d485709e4b055479253dd8cce12fa75ecebd02b6059c76253db873e03fc0d346218d8e4e1a109c62104ca09841fe84070086029c47482131ee518861fe8407014e477c7b94213a5d6114410983f50c4204a2362c6b30d894f665e08bdb0e022f723f1cf1102aa3b42313c61b0c4d01de3f180769f3f08fc7cf53d789aa06029eac40707fa08dc7d45385a70a3c629e9d3cd221d4f468cd814e9f3f08ec7cf53cf899e25229e6c20d040e0bea920c48324814f2e1b581509c371a0c0fa82fa9c33012403488530989385e70d8e170a7638629e4cf630a763d72899c435090e140c3579132941f1a6c50753c7832e0bea9e2c42d0a054e3e2d2938e9f3f08dc7cf53c3846e3c226c3c2371b0d4f067c4815d1e314efe3e285cc9e4308dc79053bd846e3eb29ddc12526114ee609280ea9e8308dc7a053b7846e3cea9dac2371e7d4ece36384350ba524064808de8a427112c266818f242549d63639274a763083c9d7c04920e94e9e1d085f2a5ef4bdc7ac426384c64e9a9bec2b526f94eb60b790a2a71f00c49c753aba2760cf41bf53a9855e0acc0eb53a784ce0bea9b9c2af26e5415602782070afa4152872c54721c94e9636a8abb0e0a1c1c5a4531b880e4c6a87ec4e1086542ce8af816721f91ec685987b11fad4e8e22487aca743102c70a539f904e076a88fc65322b543c626690f1223d0fde02483f6a73b44f425183f8a737008c078539982c2059c7825397858a44f29cac6610cc61d02953c44f0e861cfc33886e9227a0fcc95383f4a72744f4335539186b22c129c7c44b04be21f643e8076a71b4ae40a8538b89be18b2880c0770eb21d443ca875d220245ea811c32902b6408c87e538989f6251624089448bb7196c32e85daa70f13540bb8500a6130b1c98452df82aa4b7c87e538582b63d7a9c1c2b703bd) (ReplayFast.packedGroup 6 0x31a407181d900fe06cc6358b5516f231642aa856f089e49525bccb45165a1c0c33e8b79170a2e8c5e4830d0b2218d432c8bdf105615bc42485d723d92de65bc8f63069e2c425bcd0670e5a13fc5bc4c6b8cc60e849b94c69843631145308315205204aa629c59b18a51e2e5ab8c450545081618682050f1619625abcbeb188a0a4c6338b5715f9319e1ce866503ee4dca5f5cbeb05262d6a632cd570b2631aa5f5c143165e2fac58a4c5d981a068a5f5c221163d2e2e5c5859317d5316e071812a988b086c14b81d505322d3c464c8c9052e0a642ca8b5a9773113c2f9842d222a16b25b8c0e303152d665b88aa896a308f473348c98ab6488c14e88c88fcf2d443f38e1f02be38aa3f3c1570fcd2d460b08ebc919316642ca8afe880b0b4c30b80c6843717fc18a82cf236a4ac472d80e30436107c217803f0a0610142ff8e5b0436107c16780e3085e140c14b874710b110163a388f50b2e232210dc3152102185430882cf01c6396c95891b502860abc202937320ce0e84659821b16a21604911829d0bf201fc7298f9f285a2ee25a8c6d3053a2d645a88cfb17be352c6a68d4f069e1bf47b14b5198b62d425accc451ec62d642c6929c96b32d642cb8c670dfa31a262ccc590b1616642ca8c6498b331642c7859318b9316662c859b1a95086e18a90810c2a0b3c95891b50532086c65dccbb1a92163c6a84cbb8b1616546ab4cb3862a420430a92b1236a0b3c681821b1966162c2ca8cba84370c5410d805f0b060f846b14d03862a4ac48da8d032445358e8b189809a070a74614cc2919ff32dc2cd8c26985316645774405862a420430a8611059e038c06d8e5b256246d40a185ff055e0bbc20281e9028e1b4c14e807f19fe340c61493e09a07394c6228bb899ff33fc3694c298da6340c6b185890b2e30a26b1ccc3173e0d4c6484d03a4ae17f46f78f5e99ff17f492b4c45988a0d441b38b7f0b2e2ef2622cc45069e2e342cb8bf2988b340c2c68c4497732ee41b3834f19fd316e2c88af8981b4f440a44bb997ca2ee41a88b9a828f07cc0a3440585de1064214842b0a06053c6068299052e082c2e58081080a27ec4c188eb069e394a202c3e1080a358c42d4c0d804e006c60681fb05261b4a606c3e105de15fc60685fb24ad303621584190b9602145548b7113f6260c5488bcf86a2394a5b8c59712b5050e18a839b0286517c84046d398b6401c6a8461b89d613a451c414783f226020a1c39b114a0c541579257079e2f3c5b881470f8a41ec19b861b0c4e4f3460681430036011402681f90da64c1259ec4eb09d22cf2691c4eb09d2348a369c6d3053a1ccc57d4c29970e30a41b38c6695f72bec2c9859b16b12bee57f858f15f51b4e2a38739096214a420b8085015a0a8a0a1cc0d114a0c541cd83370c4e0f3c5e78b710aea050c30982d3110a0abc30d93cd0d1a188c83d92570da626040fd84211b1617cc2bf4d8b8bf64a340ec4c0d862a0e6c19b86270c260b4c15783cf0c364f3434686230f8a1b4c45281f5052607644c0841917a717442b54bcfa8be265a5bccd6f1b32059c6c54b71a8c20e6c5b890a30ae92dc6211842918192dbe5b78b71179e14445ee4b718a1a142c5e94b6f96e22dbc2848b7884c301341308098a8c701344c05461862a0e6c169945f8c260cdaa2ed45b15a61394567545b95b62cfc2738b4a9ce339c4124824b1ccd516634e816508de2f325cbcb99174213945cb545787ea1292982c39b0da606ac982804d00511b4e0d986d2a2d3453c8da41e983da07a2426c67b072a4774426823322d150d60f5809528694a8e18f926900c24a8aa2ac5e904e1514e2d78432a86726b405952918bce423a606c41b1819264e220899308b545fe3c790c904b2004c8bf51b78146020a8d7c25f252146467ac8401080e3f2a0f4c1e900511a1e34386f0a2a305f493a50fd858e4a1286dc3dd22bd09de0f58276a08301bc22b9040a1531aec27f501380a242a26fec41d236d073627b83790d9d071e0e68005038d37d66fe8f95040637d26fec1ff040237f2799c5a521b537be2b08f32880b3d7c2b08def080a3e6a79fcf9906523c7a728c55303713366314862309c1335e1948f0e9963184c31185728aaf009c0dc86290c46155c87e4c5b9962316c2c48c629963165c2c88d48995b32b479f85631ed91ebe3d78e9a995b157c2b08f34995305e48984c0d8aea0cdc05e84df22a129fe17782e10429299e26d91af22a60674a0e919094a7028c97149b389b62522497c23921751a9e2408a2280d701ac0338047025109b613690088d4719ec34f92291245182635186090d4d0efe157831305f50eee1cf81aa85b30efc16c83ba86c324bc1a4836306c22efa497c92f175e0d9c66c492f86a20d3c5d9491b86c60d4466b4425884610943484919923229fc52985111235246648c8a670a1624ba4c4d0131ca125664c4895904fa26ca601cc03195230142888cb0980732b46018509181932b6285850d1959345e1a1835d06aa336268acd171a2a50cc68c4e539ebe3e7c11c8e52a8a302cc832544f809201a27dac23b1f69345e36a8d169a1f1c146875401869a5002705c4071c15513619f8ecc8eff0e2c3bf511787be445a7fec44b1ff94aa611692a8836b159c0da4bb5863a2ed28b5c0bd22d50afe32082bea89710e4a0f53ed8062)) (q (ReplayFast.packedGroup 6 0x138c2a4860b0e7202c430085d716ee31dc7da89930b663d7c1178e6493272cb45aa8351246d01f620b8017014203140ba843900fa443c4c983d5082e2dcc7af88f1097620e463f8c009327264c5bb869d18f931de58a859516212dde5a9859516c12dce39b91d5143f19cc65d499387aa264c39b8b5d169e16cc589499393261ce24d9cdef073e362c635821b0bfe2dcc668899701c6316c1ea86150c92194c70f873916ee2dc469589b30ba63d7c4c9cf5b0b62264c3008f5d08a6287a4c9c5b11e863d64300853723f6264c74d49b396ee32cc4d9908f0ba631f463f869d1c4a349c63b82491d3e14dc6574d2798f23b2c7a2846f1a4d38967a6869d211e31dc1248e911d5e11bc6534c7fa11e3a8c63b8f4e98033fec75b8c011f9131f66fe8f6898f314dc7a44c77845e095c63b8c7d09ca31e2600c22f04ae300463f850d18f1387e10d8b7301c6265c329864907aa1cdc2a48b71244634ae93480829967160c62c4b7789aa13ea5b9c21b19664d4c18a81431bde0e7c45682d30ca619241a78c6b1a5637e49348be71a0614345bb859516e52f9e5fa859517cd37e65698ac10a1a2b726a5cd4b1bf237f62038f7c9bf314dc76994591f01352e7b485371ecd34ae0a18def073e47c4690cf7f080e3daa681cbd917aa165c5c14cb39b16050c6f7839f029a108c0a48017062a22b416986530c9218544988c6b043617cc1ea8739095e340a1a7cdef073e362c635821b02860c540a9834f07aa1cdc39a8cb3115a05240a682d3095e005c211842d0c2a194c2f98d0387e6161c65d4cb3869e086c1ea872f0e6e054c6c58c6b0bfe32cc681841d0109340e2ff821b18d6362c1a783d50e6e1cbc6598735080a152468184390ba1340e18a815300da2d0c4d6808500fe1064059806100b645a49114cb382a61b6c1b38aed0be632cc21a85d095db105c9f1434f82a637bc1cf8d8b18d6086c0a185ff07aa0d3c4568aed0db613fc6fe90590d761cb42f98cb39966340c11e8d211e3642447854d21847a056c71e90911c99340e7a1823321223d82626cc4d09ce13a46954c4d9a4213ac69d4aed869e04940a985ff15da13fc0a18def073e0d3c456821b189a10e45a189ad016601fa626c15301092d0e7aa8b431ed12bb61a78e8902a644c410d864f028637bc1cf834f115a362c63586d10c4a2bb46818061010a23c46264d0398d6362c6f7839f069e050c0a988ad04360f54394872d15da0c5496e864f22621b44312806d01b6021420c88f12446453c02d8c4d8166423c4d684a51eaa3dac6018b43045e3eea5a1c15f1e1d2bb60a9807e869f086c1ea8def073e362c635814312620c54169864902a64d7430b85ff069e49a425d8c4d1072423c058831505a6194c0a98d0302a644c46a58aed168637e40b2815f1d7137e67a18f5d1ebe377629b89929a973d6c76a81571e2931360a9935d23e223c404287e6869f054c9ae834f23e223c404087e6869f054c03f85ff167a0c5416986490e72185430b815326ba352c0a4814d002e108c829834f0bee1604a2b850b1eba513473f434f869e3d0c7778f5d1cd23aac7af802d0892440259ec153167a516a5a1cddd1d1a056474a4aed9eb205940af8ec295c331342758c5691e3105c20d852e8a1723c42858aed0a122b82285c50b0a1a2d0a6f7c31504360f3a6c5c21b062a0e741e74d6384de45241384d578476408a6a8c39f034d07d61ce81f526e5101618a80db08092e661a88b989a9f014c227934e9a9b1c245f74c5b862a316a6a5c15326ba1f9a6a4c15b1e1d340e4568149221e0b3a67dc1b303b132ce9c28e4a8fcf1f9c6598ebd02c63c92659c7e71c4931963998826968322b40a78c65170d0d9e20e93c4869f0d9c598834f162d0d9e1b38353160d276e78e8f58891f144424748f1969a2d042888ae28adf0fdc1f9844f0add1e2e33086630e711a6e34d8df91ebd1a6e34d86991fd11b4e21983e516f10f161f78b788437050c2ff8315055e086c36986610c92209c25c82d3132e0f1483387330e5213fc06d93cd0f1601fc47889db0db6053c6068c658846207a4edc8f31712051c2c98be891e31d1c478478b8da60c5432482d3024a426c10d83150da619241698661055e209c83381b3078a4f340ec8143096212e44cb87290e3e17fc27f80db024a1e2c2a889db0ad51e2e14893cd189644f40268b87181a14b48c8878b16de31167058e011fc11e2e7008e968da70c54622878b053a1b4c169865324451b4e10d82cd0da61e2c14e8c4517d6376c9114beb853a318a369c78b053a3114631821b188a1e2c14e831518ca2fac21a86d30ace038c16685ff055e199479884fd095e44ca369c6d303b243d42b74c6585a624c432985cc97d71e2c14e8c4501c6488c5f589db18c731942c7859b18c52fae3a388b493b7086c2b380e32262036c14e829102862fac46089db028e10a40a74beb97d631a64428580916b22d447a4beb8afa169c2278c6b0be5276e148821f1182169c17781f924ae276c0d39009024a02b25efcbed24562e225d1c5d125da46f25c3c39f18b92bee2968b6f1eb91e2e622878b15f523262c7859b170d1e2e46486530f1615445d182ef0b0217e42b54ba39192194c3c5855124ae17f42b54b7988d61a443164b578b8615aa464c14304362d5c3c58beb188a23242ff82af14c2) (q (ReplayFast.packedGroup 6 0x18462c8c67176d0f1603e837703da31ac57d82af062a472c91983c50d470e7c8a18529034d0f1603e837703da31ac04f8afb078a2f549b983c3078204943514bd58cce142c6bb8dbd02ba36125dbc0b100b6028257dc07d06ee173439b81ed18d648cc8e58bb7013e04940f6807d06ee173418a93731172184414e829915c60b5257ac44921e11a8e03e83770b9a319404f836906ea07b4919814d242a2bec3ab86a315c6017c0e7802915d3041c063846309752b8e53080668d470c5408082170d450e5e33086670a1636146df80ab95c62ba204fc07d06ee17341ba83150256039c1639151013e02ac1cb8b3d053a2bd21cbc1ed18d601f41bb839727ca4dca1cbc5cd0e6e48cc8e58bb6815702ac03e83150256039c8a881ed18d60ddc91991cb0b9a1cdc1cb8bb7873e2e121cbc4af013e006403e837723960fcc25c81ed0b9a4dcc1cb861d196502ae04f807d06ee0c5409580e722a20b1c65481ed18d602ac6cc9372815700648e5839f073a0f0405083c50372458c055862928ae142c7c34b8592ca152a04fc1ed00fa0c540958b8506ee2bec3ab898106d2039c1658ca901b631ac1578bb72466472c2e682f3073e0f0c1ce8605013e169c02a85f50d220fbc2bd915c976f01f41bb85cd18ca07b418a812b01ce4dcc45c8b998cce12ea5c2c07d03da0ddc2e683c105324dcc632890d8cca3162351cb3d176e31dc7908e3683db01f418a83770b9a31940f68afb0eae1a8c095814718b1207e17b881e8d4701f41bb85cd0d460a745c246a383da33ec080807d06ee173418a82ef07ae0dd489881ed19f61ccc45c92750d46264c4868b9917933b4c2038ece921b2ee44868e40977339d42038e6e9733058c63e46a38d460c5403e812515eb02d4654812a8d4707b403e83770eae472c2e6837506d20cfc18a8c65170a2e6493a812b01b60b1c3518b8715bf013420246a38b9a0bbc45c85b1167a37d45618b0115ea2bfc57b8af315be18d43848393025e1a8a59ecb3d28b92ede5748ae315d649425cccb85062a2cc6073812a95d72bac0ae81591c592bae74181551e092b8e5718aeb025e2b4c3848ada95d72cc43848b2a95c72b8c3848aea95d32b64597812f15d12e2e730822d1cad2e1618a82ef03da0bdc157804500cd2bee20f84310ba5101617782f70809243662685631c751d5e20c842b0ba51016037868320a50f168e588f1242214ba06bc163240a1d5c06b41ed862a07b408080e7041204aa0f7c463091107b603e83770b9a0a648e582ef03d607b44ff83752262243418a81ef03fa49d420283c5041231941fa83d70bee2bec2ff8c7696d305340834afb9f4a3fac7dd8e6f04b2413a4ffd05300c20e5a202c07d06ea0c541bb85cd05de0a6445c83c500c21014a2e48b98e6e0f5a2ffd3d52605101603e8377078a01842e6829905de0c541eb873716790f1603e83770b9a0e5e14c807d062a22e4095421b97ca2f242728bd480fb0c5410d807d05de0f3a1a8c41f083207a21a7c431085607a2195c39306550b3e1cb884282870d4c3d3407d828631ac6f7839f069e01f416792d9078a209c2588c650e6a1ca457d835117390f1603e82cf25b210141a78def05e631ac10d81430bfe0c544ff88f516d2107c20c841b083a0abc4c988c90ca645a44608551078923d618a821720d2017c0ea81cf16ee165447b88f500512dde475803f00512da603e82cf25b20d3c4c98653043627fc03e82cf25b20d3c4648ddb21f248fc1ea49ff9262086c4ff812520d127fe2ff8d8b1bde0bcc1a7807d080a0b3c96c864f062a4b744ff8b6918d60abc5ef907f16d629849bf4b6998d60abc0ea8bdf118215445b449ff843627fa567cacf0c6a2b6204cc04301310d465f7835117752dce13e8ac296db18d431d8bf296ab21247d842cf9bde0e7c635821b028617fc167843716aa33444cb80e307aa1924329854914464534695842d0ba62db47ae8b730b2a16646168c4306a231c25b9cb730b3632dc6a9835119f92dce62f8c3f06a2309a5b6cb6d16e6314c69c4b738b2a166462a4b6d96ee2e142868b7316da166c6304b8596e62db42cd8bfc96e716545b94b7796ee2e142868595180d2e16618859719712dde605850d19892dce5bb850d1ac22dcc69a4b77984230545b9c3e716e316cc7b64b6d983614346aa4b55859e2cb621b8084945f0c3464942cf859e193c66891310d9e1cb43948a2f04362cb45aa807d080a0d3c6f782f31b1631ac2ff82af17be2dae2c18b69977216025aac31500c20872596ccd100fd0b3e10d82cf07a926ce38486ff17e918565db8b9917b50b3e30a807d1bde0b3c1a7839f18d6086c4d99069165a192425c84b10e6644c42968b6f16aa2f846ed8085082e0fc46224b558b322e22596cb2d059a44c44648ddb132523264648b8a965b0c548da89929367049430a49939326166488c499397c6166c5c24615862a17fc03e8def059e0d3c1cf8d8b18d6086c169812b22621854324865300fe49a49118cb326a645e46818d2117ce352c2868f4316da2dac13e8b68859f038c0c2407d9bde0e7c10d81430bfe01f420e842d029a0544668899701c60f5432982cf229a2dc4695910e80fb37bc1cf83891b1631ac10d81430bfe26cc20b841b029a0544668899701c6316c00b83d50c5e18543248653059e028437d807d0316) (ReplayFast.packedGroup 6 0x49a404982cb013e01f472580a9189a12ec333837506ee488c30383c326e633ec62993671f91314e656821a989b49a404f9223185b1cdc3034afba4d2027c03e8c2d07860f044138afa985b30b418a9269059601f41ba8377182a488c62c829d117219949b98cfb189a086c628c59915c1313611982391f2930b618a812b24d2024c165809f00fa0dd46169179189a209c92d83d7073e0e846288c5919fe15540ec942c98a3021420b841b170a23c2626c37506ee0f0c2a38b3f182a12ec333937319f633fc2af8c438ac23e92616c31524d2027c03e8c2d0786310c60ac6610c9230549b94c4380fa0f0c1e5831524d2027c9118c590e6e199425d937319f60b5430b88390afa1802616c82724b62bea58ccd4309ce34ca588d2c30f4d1b761ca86dc8237050c8f186771929024e165809f00fa0dd408d8b191622024c9348c43132630b4622cf6902c63b3a621d25b00e62dc47b64c27967e3e22049cb1902360b2c04f807d06ea0da406d82c7187e309c4c993c1115a084c5c38093143e458c62c4c3f80c20a5c10c4c279632046c92d831500fa0ddc1ba809f02362c441638c2705963da4616c55f19fd309e59f8bdba4461cdc5ed4b71816a503c0584b119632046c04f807d06ea2c445b882c7132601cc14b8b7896e3046c58c8b1100fa0dd45b840d7805a035a5b8d26913252c46588809f00fa058c5b89269187e35e476c83c126e6094467d8ec896e3027c03e82c7168308fc9da4b198596027c03e837506d20ddc18a8b41184e30a458c812b095e036c1638b71185a22b45c39259276a094479a8de107fe3cda58cc07d06ee0dd46138c290236027c58c8125187e2b542ca8ad8987f058c765824b1db12dc656d8ad524922dc2616cf0904a24f02614cb17158a13ac5854b19824a01f418a861081330e7c1ce80988c230abc1e08b1905aa1844105806a984f046c5888c769683046c63b807d06ea0ddc59e8b109633083c5714b11847e0b2c04f8f88961b19ec19592290285046e18a8b41025601f41bb8375168212e46138b3d09620b2c04f836901920b1c58c8b0d16222c5c5838b0b161e197c22e8639055a19ec1f3811b1f4a3fa43f2855d0c1d2c6603e82c70596027c9de82511631309e03e8c1b168201cc05a4c2198063e1a60dc3cb104d305667d82d496831924330807d062a049416a8b4100c233ec9b98c018786209a5a0c3150c92049416a866100fa0abc571882707864cba130c2f71682207c1304b5584723a0240fcb87034e115440f4b1980fa0c5409582c705963cea4accb0d162e2c1c5878bd512b22c6441e850916a92ff60598b3c97cf2f9c12893bc97cf08fc7d64b97847e3f225c0c37506ee2cf210dcc4d04352cfe5cb8b81167e32ba5c0c4eb09d23282570cbe715c213a42728b8097cf314462b84e717192f5638486ff19892d4e109932d220d2b865708b82967f139c6534959962e2c1c58a86310f4d109e3d1842712b110c62189298943f10bc21480288da72cfc1f38b528d47010c0504629977a08845d442dba5a638ea165c07d0da61a8c25a837706ea2bb404f8369062a0b2c00b802301b612e425785490a860fcc16d87e3029a031c30b862905aa4b3c0ec8607143d1f8e1cf83bb014e0f5a16dc4d509a2031a165c6a3095e01f4369837706ea1a8c25a8a7f05961f8c20c82da8fc701f41bb86a3096a0dd436982cb14fe140c21482db8cc2187430882f70cca0c5409282d507ee07b465942cb8d460b2c1d086d3062a1c941eb87e3055e082c6358cfb17a90b2e03e86d30d4612d41bb837515da027c18a82db0c920b241654be5972a2eda3f1c07d05920c5404f86a306ee0dd425a8aed0da61924165c2cb0a920dd41b482af17b60f040538045041630341f9899324460a747978c2917ca1f8c1fe823f1ed92f969818e5517c708e47b64bdb87ae181c177821724450b6e03e837706ea1a8c25a86d306ce0da418a82af130a0b6c5eac12505a92de6118898894ff107c53f42db8c460f9431487d305b607b453fc42f0a051b4e03e86a3013e0c54157812b058e12e42a48a7f0da62bea4c2cf3116f11b4e03e837706ea1a8c25a8aed062a04ac1b484b90a860abc06d82c7095e15244c28a7f07820b2c1b3890d05ee31649118147239e106421486d2921b24349b94a7f94fe0f0414c9015197529fe53f83d68d4701f41ba8377062a13fc07386a302552bee30392228d4701f41ba837709fe040435189ff841233ea351c07d06ea0ddc27f810101ce12ac23d84b713fe108c217842909aa031c0f686a293ff01f41ba837709fe039c25b847b095631ac080809f06d20abc2808417083e106429489ff029e0534011839f03564b3c99f89ad1b2127fe20f8417018e0b6c351ca6126fe0f161f98cb285b7106420f81ed80be449a04fc07d06ea0ddc919809f24ea10d425a8500813f01f41ba913115f60b6c157831500fa0ddc1b4837503da31ac04f923323961734109814f029a005c1cf914326e614a430881ab05aa029c88783d713fe17dc13842db95f60abc18a807d06ee0da41ba81ed18d648cc8e5833f0d460f145ea8ac11bf22b6c5658ad5158a2b74569867b072618e437f82db0dbb48d436e4bd5878a01f404f806106ee17341ba8c6513250f16157831500fa0ddc8e5923303da31ac04f8afb0d46173463283c5053a)))) (q (q (ReplayFast.packedGroup 6 0x212419587250e6e1bec04b807d067e0b3c60e81f51ab90b3e37d82ce861b07a408d873700fa0f2c04b8369061a319c2a48f4b04fa3322186cd011a0904b639b807d06d20ddc68387370df60c3415e8849025a01f41bb87250e6e357a096c07d06ee0cfc33e832b1e2e3ec409685071aa2307a186c26103d21cdc03e86fb012e0ddc4158a2f1ab50b3e186865884c31cdc03e84b506ee34c439b84b500fa0da467a81e90e6e12d404b8d2f00fa1bec19f830d0c620b3c3d341e9842a1cdc25a81e9189d085608d807d0796017c1ba831503aa1eac06d8549042a01841304215842a0d44042809e83d301f41b48377067e07a2130c07f013d07d678b8fb1025a141c6a841e98e4a1cdc37d8547188207a4096812f1aa22ffa0f4cc6f1e2e19f43db884723c631b208dc7250e6e01f437d84b506ea0da41bb833f03d215240fa8b9d194607b40968c8f197e330408d92291e2d046e31d811a83eb0c540f4854700fa0ddc39b872507860f2c02f87ab084e425c095865306ea0da4898807f010a29bc02d841908360eec8a7814d1d7507a603e805f058e15b42a4807d058e036c1e5831503ea30fc092821510ca219c0f441f580fa0b1c1e58125016a37d457740978972025a04fcb8b046208dc7ca409780fa027c073837506ee049404b848d18362ff20dbcca90ae5025e157807d06ee017c3298661176a027c07380db058e12c42a6837509fe0da418a81f5073e2e1c9b9806f24b209840268097130206dc5a98d51269618b426c85290e6a09947ba4405920237120fac1f5055e01f41bb805f0ca619845da809f01ce036c16384b10a9a04941ba84ff062a1b6420b841f083614ac7c386dd226210142858c6b0e6a07a415146dd80be01f404f82c707b11b661bb8653176a19841578ba307b11a0e5f38b551cad0f161d086f483eb0f14157807d06ee017c3298661176a027c07380db058e12c42a6837509fe0c541ce81f5083e25ac4708aa31f0e2e8c48c8cb10e3e1bd22b6cca907b1101605680b524b210120fac39d03ea1a0a2a6c3e508322e8c2b9448d8962496404f812517b510163298bb50cc20ddc1e583c105220a5c4509373009a02840fd8b65036e15ca1e2c2af00fa0ddc1b4837500be194c04f80e7058e0f12130cb87009a0e7c2588661084609846a8873508aa14a42148404878b12c40648bb50cc20cfc3088bcb17ae2fbc5dd8bd10c760ab433d865f08ba497c3f287eb20de183c42286d90a9a1a945ba8b530b6235442b6850717d20fb4246409f80be01f41ba8315212e1eac095809f00b6306c39a83c5226202145378417083a209c3298bb50cc20f0c9b98ddb287a312a1e2c31500fa017c25b84b90962306c39a8653176a0dd41bb84ff06d20cfc1e288270df6086c5e58bd717e22fbc5dd8bd10cee405c28486dc8e6b0e8438f83d68c232f2c5eb84e517dd0f1603e805f062a425c3d584b7097212c4095809f00b6306c1ba837709fe194c5da866106d202c45b892590ace2d94976882707861c7c9b98529078a02540a681ed16de34821e2cc4b0afe0b2e2d38b908437311472041ed9016309c723409f8f5619841578c0100d5024e7198e6f02b2389a02fc093096e024c073810100fa0c5402f83c1025627fc107890c80bf024c07383150256027c03e83750126040410d80e70caa0b2c1bb84b515c625540f7805f039e07b4956885b09d2225204fc2cb013e0f143088231172d184610d8c76878b01f41ba821b00fe0b2c7308c770596027c1198e8084f31c24587421b8126039c08082cb013e49a425584b519f6086c13c83c518d639847408d7504664dcc1cf852d180639fa1e2cc6b1f1236647a5824b26e60e7c2968c2084f3086c03e809301ce49a40808cfb14c209e4887937f096a12ac23682cb06ea0da408883c5170e496465943c598d60dd41b482b7029214b41e280d710162dbc76b43c598d614b41ba8c2716de392210dc07d0126039c934810119f6298413c910f26fe12ac1ba8085082e0f120e0c1c11d9d024e03e8adf01260f2c14b829d104e488a049c21b00fa0dd43088093010a2b7c45c82c701b60ddc18a873518a201841a882148e6b01f430883750126021420d8417058e0b2c04f831517c230b41eb8735170208649114b81824a184210dc09300fa0dd43088085082e2b7c45c8377062a0abc10d8125095e2e045ed4be1873e0e841e18b8497b7382c9184b8187e249641f9866501660f0489e4afb8836105c1cf83a10a65024e56f88b90c2201f4163809f06ea0ddc18a8c3f0126086c25c925b17b5024e308807d058e024c04f942b013e024c03e8611058e50a256fc61100fa0dd403f80931c82391409284091b81108e4568213170e3cf4211842915bd22e6308812511720b2c57d840b1c1d2bee20388b98c220b2c7ef8125081a3812369cc431fd1184603e837515f601fc16580931c8e2bec03e837506ee30a418a8afb00fa0dd403f8c1501260ddc5c0861104f622e43698e40917316cc34b8c53117234a42758be098a70f0c7274611862a01f40498afb0c2204aa626c3c11ea518461ba807f0c2238f2613cdd91c4126261198988982b2bec049809f00fa0dd403f8e4a95f7024c04f831502562bec72580a900fa0dd404f82cb15f630541bb8c270972313260ac31524d201f46298c011829314e57d83150256) (ReplayFast.packedGroup 6 0x78618a807d069e06ec10a811b012e017c1ba836903d20b3c25d866703c20e7c1e088d104090c360e98653055e0c321a8c11b012e12ec02f907304090c368a78431143e051a102c05b01622edc84791e508421294233914e83c30b3c02b837507ae4dcc13d829d03c208145ec859b170508161ba8369061a0dd41bb836907760d446a6820508062dea0f4c31500fa085404b837503d201f41a781bb042a015c08d809706ea0ddc2464099814e02641eb435186ea0ddc5d58b7d084e0d42201c221177e100c5bf448d958e2b0c56d8acf15b22b4c562827d0807078c1a8c70904090d3e02f8315024a425a186c629173d0b2e1579373008a07ea0a3c69112ed046e08d805f028e07541ec411b80fa0ddc1ba84b5062a017c08d814703aa0b2c36e92ed16ca1eac06d82af069e0d445f0854b26e64054092929b06190d3e03e837706ea12d418a805f0236051c0ea82cb0dba4bb45b287ab01b617448e28be10a960d3c315812525364dcc186cd651b26100c6cb42cb853224e2130cd8102aa35e20fac4db0425051e246859b096a01f41ba837703ea1a9436e831500be07d40a386a500fa0ddc9768375023612bc09587b7061a025c1b481ed029a318c13087e318ce45e4165928c8fe71fcc11f8f888fe7058c84146a583ea017c32986a50ad51b6611f882a8d4b017c04b855118c517962a98980828f01f4163805f0ca61fcc2a8857300be0c5408d807d06ee194c04b84b5058e15340a383d7073a1fcc2a883a1073e0bbc06d82af0bca0b2c72885d11746161c1f784308a9b1994631414780fa0da41ba80db055e0ddc02f8653096a0b1c1e084af0d4a2e1c03793730a9a051a352c07d058e017c329837707b24f7c2f2c07d06ee4bb45b2837500be12d416385e50236107c20c8b8518d6051e0a387f28bcb0d9c52583d883eb07d408d807d06ea0da418a82930bca22e4579822115e11a0e9e182da8cfb1bf458145e5862a046c149848d061a07d425a807d06ea0da41bb82af095e04ac2f287b70d060d9c57685430fc6202c033804718d617d430284e30d4a19f457946a59ade2382341c1ed0a96136c8f8814f073e2114a1b467d895e04ac1fb82930cfa08846198c3507da3b4233ec29302aa08fc33e8221187119f619f86310cf61a9441e82bd04423c5c1958c3b04c22fea246c05f0ca601f433e8551091a179416385708bcb017c2a8811b062a12bc0958b9321f2160c2f2921a891b017c33e85510db20c340fa811b096a194c03e837506d20ddc18a82af091a0f5c9b98683095e04ac3db80a711ea07b42a58c0d018a45e426d91f10c5a098434885ad251923d61b38a4b1bb520ae9b88f188d0707e40f9805f0aa2025c329807d06ea0ddc06d82c7086206dc3d98147083e29fc5598a470ba213ac34147b3883217442b9448d80be19f42a886d9091a0c3403e839f07420f04415811b00fa0dd418a87b3095e046c25a805f0ca601f41ba836906ee0c5415790970256074c3db805b11ea24340f6814d018a4e2a486caed176d23d60a48431130a07b2415c3a105de017c33e85510db2123425a8653062a0abc415812b286e2daa415c5510ca60abc06d8b6a8cfb12340fa811b012e01f41ba8369062a20ac63188b90cf920ae04b8c63091a1b6441548e187820a7403548b9853a1ece09283d7016a12bc74487b30109211614e83d690570c3408d84b500be01f41ba836906ee0c541579097095e04ac0e987b7105607b42a584db23e2053c1cf801703f64dca415c36715da150c3f1880b00d60e841e085f50c09202e14e8be48fe7025c63147b780fe02a45ca808507ae1ece57d854a8dbb0d9c52546d98236025c18a866505e60f5c5f5848d03ea025c03e83690cfb2c7c1108b2e891b0c5408d82cf0526025c5ad430d812e01f41ba831502360c340f4c29303d10c3603e8375061a2df403e8375012e166c5d4442786ee0dd45d581e103ca31ac5d28bad0cca1bf46269372861b07d408d809700fa0dd41b48377062a0c321ddcb6d0c622f32186c30d1586166c56c430d861a0f5c1d0842704fa0eea213cf53084e166c5c686fd171d0c3614e830c884f08845de43bb84422dfa186cbed0b362e220fac09700fa0dd40fa8b7b0b362e7a167c39d05220f5a149c39d05260f5a0fac09700fa0ddc0fa8c2f0b36330a0fac097061a07d465e82cf095e32aa167c09700fa0c5408d8369192219ec1dd833f084e0e7c16783d6884f3314605832b0f661fcc24743bb92e60b3e14e8b1483eb01f41b481f50b36308a0fac30d0c7613ac03e8369067e0c5433d859b18560eec61886fd059e478c41e82bd109207d21ddc973053a2bba186c4b5184a12d404b859b19490b3e6118b0d17f109861d085210fc61bd46a8932d0255085602f81250f5504b6329861d1af235bc16381b6823704b408d8737096a025c03e8377042a356c2758d2e842b04b408d873700fa12d41b48377042a319c13084eb0b1e34b2130c7370b1e356210ac21509d632fc66982211a0d08566518ccd044233d2096c73700fa0dd41b48bbb173a04b41108ba6825b01f41ba83cb0e6e025c5f6805f18ce48ac5c487ab03d6036c47a411b8e6e01f41ba8369025a2eec096821502361cdc04b807d06ea08845d381e998ce2f7a096c07d0df60cfc0f48261025a18ec186867b0f4e210c41e882f057a)) (q (ReplayFast.packedGroup 6 0x143c01e927681b740bc408883e813f1c2c7b1409791320226382889080fb407c921405f9b1e35ca02dc58f1519013621e853b08b61e0428a40478a7a3d9a015c31500fa017c023808902560b1c015856d016900ae03e83cb012e368404b804d01120a7403e83c10796011c18a812b058e016c02f855b06ea027c7d78237173a00ac03880da813f01f4023831502560b1c04b804d0796039c08d837506ee3d0459f4097809a022414b829d00fa0f04023831502560b1c073805b0236025c02f855b06ea0ddc08c809f01b6109401593c3167d00ae15b890100563cec11b8ee2813f36646c38b3e809b01f402383150256032402f812d00fa011c18a812b058e017c1ba809f009902ae29c8f7e809b01f41e0804701120a5c157837706ea017c329811b062a04ac07382c70156050c08c80db05220a743088b3f26e6016c3418b65015a01340508d512696448c2e884191302154c2b840dba6e6011c18a812b01b6017c329807d06ea0da4157821316a63034214855328c5050e1e5809f1c9d02ae03e805b008e0c5409582c700be0dd405541118a46372a055ce47013f44c41ec408980b6011c08d809700fa0dd41b48377062a0abc09580e701b601fc04f83cb07822cf46cc842326e6022440f8e3701563a0a06bcb4916961bf45a64089862a01f41bb8375012e046c02d80470256027c1e580e7167a022416393b6811302247c6409f80fa0dd40238315025601fc16380db01ce032402d811b012e0da41bb833f055e2cf406b8423013e2c2c5628b17160e2c540448635080a050c42187b9081611ca06bc6670cc636ac6ba8da904862562044cb1704f22c5202dc047023601f41ba8377062a2cc427f40478236025c02f807d06ea0da41bb8047079602241a782c700b6044406b841f085e2aac154907310b104460ea82c70df6194c19f8025083210a455583bb029e07b410f88e311ee23ec46d88cb16da28bc2728b1081af016c03e834f058e017c0e980890236025c329837702220adc01481450c3a187c0638b9908da213c9c38d6f1b32035c6bc414580be0d3c02d81d3005201f402383c3062a0ddc1b4837500be025c08d83cb01120d3c163805b03a6075432982af00ce2ba406281450c46159c10280b1012a09ac8f886010df1051657480c500ce0f2c058862d09be05341e58095028a25cc34885bd0b5a18020a2c1450b3630dc62082211855051661b8cbd04423412069cf4d18f23d2a05bc233212101ae119823f1cb9016e18a807d069e0b1c02f81d50112011c1e1809706ea0da4157801700b6010c0228c0d0cca01ac464409987ca15c2044c05f0ca601f41ba831500da01fc042805b0832022484b85e5036d022603e8375010a106403f805b172a01b402f8653058e453c0f7831500fa0b1c1ba8085083a0da403f805b00be01b420c914f03a6106c0308b952262028c02383c30796046c04b8377076212ec333810708ce05340c681ab22f2149c348820518ce02640448ae11192166c2c98d231631022605b80d307f63f0c0448eb481a73eec0448eac816f3f040448eb281333fc47b640478236025c02f865300fa0dd41b48315069e0b1c04c805b008e01b404291990832106c1eb914f073e07840a681070975011e04c81e9014e0a7403e83c106d20d3c18a82cf008e0b1c02f81d3042a046c04b865306ea0ddc15780b708da13fc25d81ed06ce199c60680c506a20b2c10281450aa21a44891856a816f05240f480a700fa0f041b4834f058e017c10a855b06ea044415b8e21016e00d472040b78806034c05b80b9181a38ba201c7690f9a0fa47204149813207a4053829d00fa0f041b4834f062a0b3c02382c700be074c10a811b012e0dd41bb82af0292198c165855106ce13fc882906a872f00c446a83e886cf074c33182cb03da30340628351040a06ac37591792519052604c81e9014e0a7403e83c106d20d3c18a82cf00b6011c163805f03a6085408d80970ca60dd41bb82af0292068c5c381ab028a03142a6820508061a44255836722461fcc10d8b3f1bf905260e98397181a09840a4439786a207b4063847b09fd0d46062814d09be1534102c653055e462c16541e98132016c18a82cf008e01f41a782c70236017c329837506d20ddc1eb82f3073e0e840a4835103c3118c0f480c68293074c0a4830d143e07b420f85008133011c03e834f058e085408d809700be0dd41b48377067e0abc03f809905e60e7c1d083c100ce005c0a481ed09c613fc88284ab03c21b644ac41e183da138c296850b12b23a141198e6281330c5404c807d06ea0d3c03f8047058e08541b482af00d650dc606406b80d609846b74047862a01f410a811b06ea0da41bb82af03c212ac102809900ce50dc5c38047029231ac2968b6f08620f041cb806a88630f5c1ce8f4d084f2b1c5b98ac4840b0c5403e834f058e0784255805f03a6085408d80970ca60dd41bb805b040a287c1dd914f06ea22d21ddc3e308321404244421f91ce23948a7420586d20b3c0e982c70ca60dd41bb82af08c6031c0f483d7014e08140a681ab22f20eec16585510c5a100c375821e884b2f5c6a68bec8807109429443bb8cca2322102c46309aa12220f4c39f25fe12220f0c31500fa0d3c163805f0236025c1ba836903c201b403f80852332016c20c841b07ae12ec8a7839f16d1) (q (ReplayFast.packedGroup 6 0xf942bf8aa915322ac45008705144a08844da828b170d2e5e5548a99170f16444ad4321904e18645c183210cde10641f283e323ce15c48904b838856106449e87f70c8a172a30cc2df0c321fda54fc3e113d636bc210842b0bf2489c5c18b8716fa2a7a5c3c419085643ca5c1c5f90d492df6215841907ca00842108e230cfe42624f5c63b085610845be89eb1b6617e491349eb87c236b4331866105f219942148421004a15e454e8aa50dfa1c1436b8aa1144236c41b6837913d609945c34b7d885610641f28b7d1b2a17e430e85d3170615c43228b9705362e325c2cb8515412e3620c808307c20f942bf8b93171a2e664c8858f130d2e5e215841916fa365430e85d307ca15c432283e10bf215fc5ed916707c22e445c98b8d846e2e325c9c3e11f423e8a5c8c991130e16444994b8396fa365430e85f9004e2dfc2ea8b82971f0f845ed9167171b39ac2008e6c970718ec00d8b1f20520a741f083e50afe2e0c5c285931717250c385895e970b2a743858a2097072a842c9896297032ad42c8896296ff0f841078bda96fb36543434b7b95622aa43828a2496f308d472a4047808e3da25bac42b08520c74a0c83d296e72ab4554870b14492dbe056888c96db29d4556870915512dae33f8ab10e0a2aa25b4c9d10e0e27a25b2cab10e022ab25aac31911a12d4e2c88890968310a42109318964319cc4a1463b96423e121b2c429004a237c1b2863b14592cfe8ac8a10967b2cf44ba8349138d2cf61a1834112d92cc6598897106c62822598c349069a26524e4c66505e60bdc33189c8965f10640414b2187c23dec1fd8f708d0f10ac20c8686963f0f845ed4b198c9615aa586c8df13da0d4c5164b0b88aa01bc26c9452960702a457dc16d00fd2bce08e901891db0b9447641599c6a38a40ac8e7495e3500c1a08359177d2bbe03884d528092bb694485d495c701248a04ae18dda465a56fc2b5018a4a02567c2e305a64a1255bc95503162b5a559cf010a723bfa553c53b1f0d2a8e782853b1e051d260aa87491de92a7e0fb88c10bdd29fe2038e0494df48347eb4a4789ae4a02517c4d92501284e4a28f0c93af3ef412b8eb084c309846b849b184b2408a457c2ef0b0622ba2c0c2ef0dd216021a8c03f0b2a2a9a18fc31f06a1269e33f86430e261b2a4d0c4f921d1262618c829912e5261676781611c81255676689551c42059472346d18d0a1b424c0c6450ad525ae4de870b1371256691c8023024525567668e3e927303dc1c7854e923318c4384865891a30e74468490d86ea0b5a480c729080523d630488e5a45a0aea470c13d0679235607c8a1291a30a2c1eb48cb8716471a10fc13d074a087a464c645176922f631b8703117a248245cd13d07f11fd6323840285bb197c16e87f520b905ae76281551c6d05a60b4815502d506460978190916b451c050483d81a20334451482b9d9e0554720481f8c26100a0fbc5ef03ee17ca2aac5550b060f94014480d8d7610d42fe8f770ba24bb42b4912308f6182a112c24b04ae44042d180050002089480f883e8ed326245bc880d1cb11be63b486f89023169c21a8457244e25dc798904086a307ac1a8480b806249ca23fc6c708fd1b76236839688ff292c23f86dc80ef110403b47fd9a7a34fc3858d0a8fe715ec4e747eba216116a1f8c6670cca0fc20aac15508e91f8e6a28d470e1634423edc2e505c206aa3e6c0d112411ee619f89a106b51ede38484e528011e0e18f8321098517062e085c908651e0617082e5027a069a3b9c37f19123d0a3b4c769193a1bf464d47698e0a1c0466146f9998e327c3858cc48db31b1c36e46b582f20212352c42b08321742343c61d0ba116de2d182390b6d1a0e0fe828312d226444c6900f0b22261a31dd135189118ae30e87568c5312e403446238d521ad44bb461f8b2e28a230ec6b10d8625da308c64f05a518360b691308727040ca2b41918726248c0c887830f6917861c691c687ef1b5c80885e1082615dc289848b07ed17960da91130c59176e23783dd09da1fe43fe87ad0f96167c8778fd68b7b13249d145ad89b6052a2b6c53d1eb501f62d08441047e097c43e8005000201f48bd45538b4242da052c0a520c915461228f42876f0c1c1db454d8cf60caa296c0951af50b6e5a082da826b42840c784cd017204d43af45239eda101c7c045158fba49ea285ca9f0ee63f5a243c48717ea1c1c5ec44878e0a1c3c5ee447f885a121c23f44ff8a3e069a248c0530afa0fd2247d32722111236024902888eb3c4c2038f0e88e7169c2fc8a4a88c708c4a09910888631ac4316442385560e3c816834e842b0d940688214880b18c496241938c6a123c0c9865888070c743fb43738742372a1b3c3a921bd0d461d4932a869f18f41ac82ba857f0afc4d38a1285ab136429442cb90921daa154c4f50a950a1e32492b284f3192418b82d4821b043491e40fd81fa00aa08bc0f908ba033c24889b1022d087e1b98ab6842b18ec49087a50e9a1fac42384750c1a1a82109c687113e1742102c0a5010507be07680ef058e061a0f4c5a508861f6a0f0c5a108961f6a0dbc25f005e08dc43e41499ae650246da41458dce050e2a389d6825b05440c1412b988e31cc380870b0e1a351208dcb1b163e1c0c590403d887e16842ed875d04b63ff481d808f050e3f3c33b83912442) (ReplayFast.packedGroup 6 0xf941f1802517fe2eec47b870f0e0a239c47f86630e2e19fc6ca814b0d8a25dc6e8864f11b6235c1a08f54977701ac46f8bff05a218ec1f283e30cc22eec473870711fe30066ca86c5134d2eee03588df17fe190c33083e507c6009427984b901da238c44d8daf0d8a25dc143868511ae2eec46d4bff8c7610a420c850111f6140c38584b311ed2ff65548ab10dfa2ab25fdc4290c8e0eea5fccd7d0d892fd61bb904697e341ec5984bef885610845a8c39d274d233e20c80831cda08fc43348af82da05bc0b883d3256a0e6c8c6429188320212035c2d1115e3db45a88291119e2cbc013806b05322f840ec93f317d726444998597130501ae1688f6d05222cbc035886697d314844ae4be790562f9601280eb096a03c25a8c4030c8a209c1488b2f05a2009c0ee8b5116a74fcc7b64b518522219a467c4190522020c16888cf10cd2c861f283e1164124fe5a98888915f2234148c29124c20a4416888af07c2263446780a917b5233e94a823f16a122be1ea829185a2006c21088cf06f20dac1ba8291127e0c641eb82cf0c0e22ba49fc2d117c23db43038b8e926f258c2cc8a9085230a7414b829117c2479c5c78fa717ae24cc49f8221126d2e3e4c68a890b662ab2467c2d1085210640128085119e2e3c14e83c7052e2f845ac8827080624f432380f10a06086a5accb5915112f861f2802707b215ac16481d6971f006c2108be117ca2f9c1eb82cf115f0e7c4578b8f13692f9e1f283e105c60c642c18b9697cb0b443034be1904e0c7449e838507360f5a467c419010a0b444678749053a23ca3a4c06b1ed9024e3a4809297bf2f7c5f08a810dfa29f25f0c7030e122af25efcab515721bfc53c4bdd87ca0f842f3900297b304bc7914bd7a7e206f40df89d497a341ec5024bcd979a2af43838a7c979b1c343808a808c5718ac55a870f14f92eee1a080cf1dd52eb655c870115692e3e05089d6970f0eb46f84b838c7618ac385870119062ae24ebc9d704be096475349879eaa0ecc7a247a592b60c6451246a58e122862315c70b0e1a29e22bcc8bf0e16229a190c691250218aa168c57906421a9416887a50b862e0c2ca898697070f9401383e1153a2a344c8857f0ce6179c4af81d9137206fc13e8f909643178c2bf4a9f85c6417a52dc3e507c22c8451049878b86365431d83e507c22a14332857f0b06178c30e82e305de2a541e88705143923562cc859b15191e961f083e50af20c8435282d10f4a2eec2bf85e70b06178c31d88d513d61be413e8f4491ab0bbc49347a585a21a9419085790c761e9454e8b851542255c37e831912e62a923d2c3e507c21e942bf48b787ca0f84542867312a51e961f283e10ce6178c4af89630dfa259a168c6a50af20f941f082d10afe19cc2c191f50bc6228417182ef127a1e941eb89430b3228723d2c827004e076c31d87a5116e2a444de82811f22070c4f248b78c761c042cc8a948f4b258c380896685a3209c33086a51b2a0c8401389d905a2170c49a86430c3a07644c38957120206f45c78a2085a30c8455086a5085610641688a211192174a168c82713b218f431d82ff0e1a0d6453884b9096622dc52082d10f4a422c46a84ad14b522be21583e508420f8445746a5864215e41f283e1153219cc2c182e305de2e0c5ac8bcd07ae2892190ca9f06422f5c5e88a9f175a0c845eb8b87151228943528daf17b12eb62158421244e2eb25ecc98d0c9618744bb935b0d0a26d41108a00970f2e1c5544bd797060c745124321953e2f5c330832097af2a7c5e68bd18b122aa25e6caa9076218ec1f186690e0a2dcc5448ab10cc619fc89c8daf25012f2e331867f12ed2df6514858914390d3e17f834e953f2a7c5be805a977f10ac2108bbd93120c6414985f480b7162c02d4b7d96fa2a7c215841920b6174a5c6c58b14792df654f8d950af2009c3ab81d916fa2e344a9858912be1984413893d0c3a24ec18e81c512862e3e1aa8f98971b16342c88a8d104e24f44ea831d037a28741418f9096fb260c2c68932953f2a7c5da85930b1e257a5bcc22114092a7e2e18577085610849448a9f16f215a40ea8b8d171e15dc5cc83e507c642144c4837f16f92e365bc8a9f2512170c2bb8579085610841f08fb7171a2e3e2fa863b07c22f6c2c78211156a2ae438088d114512e360ea85690b860f941f183e1210a2e641178fcb13120dfa5bccb7907c23d925bec58f08022e3c7ac4b798af24a242bb84011f723e8c1168b98953f15e430249eb92d6268a2bcca9f16fa2de42bc829b25122dfc5c64579977a2de454f89eb176a15e25c8cb8f13212e2e5c58962971f2ad41ae8a2896a72d4c431457987c20f942bf8b910af208ec5c7457987c23f2c2bc8fd0977b2df45bc85c307c20f9454f857f177a18ec944829917092ef64ab8bb51777166c54e4bb587ca009c2ea8ba38c8a15c25bcc9eb07c20f9454f857f16fa2de45d19065150a1d5c5da8935176f165454e4bb5930e2a14013895703b206fc9f78e5497472a1414d859912ad2de65d189eb16f2009c1f092cf17b52e8e1f0916717b52de62c5898327de2de47334b7d9b2a10ac20c85cf0856106454f85d122722eb44f583e325022df45d14bad87c20f942bf8dad1b6615e454c4ba3a2722e8c5d3c02715d92e9611089b8974718ec54f898d085610642e8868507c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc6ca89770c9a193c27e80f11492278427380d11de906fe11c861f0ae60e0403582d10c760f9427b856b0c26192c5b981bf175a50ec4b589910442281483d83a702ee0cf20dfc2d10c7608e427b83e50ad6192c30f81bf07021c2c14744f789ee25fc0df45b387ca29aa27bc4f716ee06fa27bc2d10c7608e41c085730c3e13dc7b681bf03aa0a3c385855d8b662a3222ec3e5130108e646f81bf8ae60e0422e81bf256205f413c41bf88ba187c2b9838100d60b4431d841904721c2c38284f716e62af47b689950c0625ac13f8b5311fe2e54041817520f60a6c5048963037e3cfa27bc63b09ee0dec369423988ba187c2b9838105a218ec2ae823909ee1b4e327883308e115760bf84f596a6264211cc63b05a23db455a86991f3208e44c8445d85a21b4c22e855d1eda13d455a85b38b66264227ac45d0da6156c2ae83810ae618ec30f862b09ea195c03583e507c61c2c38289e5157a4214504834106fe3e640e289948abb18ec30f845d070215cc27b86d30aba1c3c4f08b93038a26422aeca790aba165c4a7455d87ca0f84339858914e111c62388a810e0a29e2238c70f0e0e2ae222ec61f0ae60e04168863b08ba13dc32184710aba269c429894f0e0e259a307cab10e0e29d22aec6610ae60f941f186190d8911c622e83810ae613dc369855b0c3e0b4431d847117ae368a238c6430cc20f941f186c512ee269c3428b6903863e641a089f70e0e283222ec6d30ab6117449b83e507c219cc388445d8da6166436986390c3e18ec386857309c60e042ae89dd14ea12b427a8a5f148a117423887ed0e9a476c25c88ba8abb1b4c31c861f0c761c342b984e307020b447b6869510a224ec4a782ab09ea12b44a3894b0cbe117423887e50fda183c3a6855d069d21461688f6d0852106400d83e110a6191c27d84b90c0e0a6c46780651c011b4e30f857307020b4431d83e5004a0f8449a86d316321a6c54889d512a61c34536867309ea12b454284b9147a295c45980ef10a12c661ec8a910e162a3249ac3e509ee24d49bb8a2194da1c3c546493587ca0f8c330869b14da1c1c6008a948da7187c2b984e3070218ec3698a9113aa1c2c386863d151a29b427a84ad147a295c22e84710fda2f5c3a6834e8da70b441ec461f85a21b4c1ec806b07ca0f8450e8b1916d628b430f89430ce6416c5be8a208c3f01ac50e8b6b145a0b447b68d950da615cc1c083e507c6187c49a86c517ae369230fc06b0c3e1b4c0358b6b145a0e042b984f714322e9c4e381c31f320b4432186cb0d0a2cf44f64ba780d60b4431d864f25621b2c514867f16ff1c0c5184b6b85a23db40358b6a926b0dec5b58a2c8da701ac3698a1d05a224d45168f6d16d716cc4ba489b943a0f9401383e103b619cc44d4b1980d6289249ac6d30ae60e0403584f7143228940358a1d004e2c645148935273d2c66035863b0e0628c4590889b8b122882369c2d107ca2c6403582d10c760f94369898116e51b4e03582d10c7628b41f2856b0c8a28a437e8a310b232c842c78a208ae70e0403582d1004e15cc2c88a2d0d9e0dec36981dd21622892369c06b0b2228b416886cf12ea0dec4e390af113628722c8c06b05a218ec2c883d9143a475c369459191be18ec168869300d62dcc51486fd14622c84510859117162dfc303497f804e077246fc8270e93009c5d381dc8ae715cc2dcc63b05a247622b9c38105a218ec01385b90ae61b3c1bd874911be077432590b116d61b2246fc2d10c76006c21088df16a62644387870512fe26644c6871723a602843d4886691bf0b4420c808311be49744c648df97c62e4a3a4c57307020b44367802706f616e40eb90af17d6237c01381d71276226c4a945738b720e042b9828f8c762ad43828abd05a201ac5b98f6d132a2ddc147896b04fe2dfc3a4823d04423ecc50481731f2d0a3e1d585e9051d2dde16883e5004e076453581d68ae718ec55a8705157a0b440358b731eda10644ca860312d609fc5a9808311fe0a6c4b18f35037f0f940de81bf13ca2a44329857291ff08e47c8460385a210642f48b5301060a543014851819e0fb477847118b162a8234dc3e510a116e601385b9174e209c0ee45b98b7226541c082d107ca1c4434d88518c8a15ca388d2b104f205e45a9469b8b722a444ca889b13c916e61c082d1004e0f8c36786430d921a141bd869b10a2077438885b915122754536898320b612e45a98953116605e40de84891dbe033c51e45b986f6009c321885103ba16e44ee905b1276237e5eb8f348b730dec013864310a2077419f82ff0c7e3db444d898d12e2416c4998bd71f4a0aec2d1879f0b720af440a8f17208a487a44dc1c51e6921461f2856a8e23190c16886c90cfe0e04367837b13d2266401386690c761c4455888511eda416c3fd85d512ce4fcc0de81731e3e487c7d2469b808e18ea1c0c06b05a218ec46f8bbb16ee23dc1c0870d0e0e23ec47f86430cfe1b221c0cb7711ee0e0441388d68703239c5bb88f7177601ac1688025056e2ffc44d80eb070223ec367864306fb1b24342837c87030adc5bb88f7177601ac46f82d10c760f941f186930e021a6c47f83811eda421434b86471dea033c4714bff96ee12e447b4b77977601ac46f863b004e006c012870b0e0a23ec47f88f30cfe25042ca8b76977701ac46f863b0852) (ReplayFast.packedGroup 6 0xec45b9870b17062fa42f48a05022b27ac11089908127024c0a98025051e04544138e86822b0a3c064835f0c761c2c1d883e507c62dcc315882b16422e1432e8485096a129c84288bf14c6281418480f9055a0e2c08a876b057a153c2a681e7125227ac2f48b8285a30eb44b0428f82a618ec38583b108521064012850301e203b44138b730c5620ac5248b2109d62e141f084af14c60fb47ba423987ce29b20e0ca8907ce2912049c09300d60f841fe84071ded024e049882702a618ec385862b105620cc0aa81c1047109861f38a8c8473054c20c808503d9086e1f18655091107060a9863b0c5620ac419806b085210641f283e307c2140c32a9085140a150c23a9077025e020449481a50146382a049c1530c761c340e08093037e12e44e880d11471070638583b10c56278406580d10af212d452441bf907a272c06588aa812712cc5fd406b8c760b4403581bf02a6024c0e0821b04c20a3c1a2834b1eda08e455e86971dea12cc2b942398c760a3c1b881bf04c2086c38089e506fa08e4461437d812618ec0e0828f00d612e41a54371837e054c049828f04c20d1410d806b05a218ec51689c71eda1a5c77a80cb01a2229c25b8a1086972f345188a2d0dfe2862147c261012619840df8153085210641f283e3004a190c1478d9512ee1b14342814f010a0d2a1b2c60f14490d2e1a581551cce055c719434b9dd63afc0ad8e26851f024c321821b037e054c03582d106fa1b3a130c21b012606fc0a980251d0e03c20e0c1c10126190c30c8bca8383024c0df815305a210a420c8261096e140c14781bf02a6086c012809304c212dc07884190852140c4f28a4d01a23bd42738a7d10660702130c261037e054c04983450b710a3e1478f6c868b10a420c85010966140a147c63b0d2e3da2130c1bf02a6086c01280eb1186279411cc0cb1d9d086e4138092819b2ab43868a74812706fc168863b04360d941a58093156a3db41c080cd0b661572066c62b004a054c214814f17cd024e1b281bf04360d2c5028345012600940a98429029e18ec11c82610e2e24a40978d8317960334327828e86970d9404983710696180c157864f17950dc61b2863b0e16024c01281bf02a610a410d814f00d60b445b9862b16420e045c28589152216cc5f34365812600940df81530852086c0a7806b05a218ec1f28a2906ca2dcc5168b0d1eda2c8434a86970e122e1450c885112260eb429086f50c2615ac5be436580d628a40498d951796192c50e85970b12296a1a5c1bf02a6009436586c8812700940df81530852086c0a7806b0c760dc45148a310dfa28b41c084f506960d94049434b80d60dc427a89c7145218ec51886fd145a11c40df8153004a13cc078834a89eb18ec0358371070228a451886fd145a1b2c3f243818fda06fa1b8c63b037e086c1f0882b06e21c1450683451b2a0e048c883e507c61b149238665152a1624552438187020d943014381804a06fc0a984290436053c3f686cb01250dc631d882b00d611c401281bf02a610a410d814f05a2106450283451b2a0984066828f09ea237a147c15307c60a3c3268be5091103360df815307ca0f8c01280cd09e61b144f080f1149203446bf4261837e054c16880250d9e033427989e101e229240688eea843706fc0a9806b05a218ec012821b08e20e04415868506e2322c07886031492278455480d106ae13dc1308eea870318ec035821b08e206fc0a982d1004a28a45128a310dfa28b434283711916271c0788a11069603444a0889b143a0e044ba447188e2373a10dc06b0c760f941f19085119e086c3158a290d4a28b210dc1bf02a60b442148419004a0dc432680f109fa086a46fc0850125233e0df815310663e5a428c9ed025e0cac3da877d02d1022e2d18041011520ce2148025029e2fa40a5482b975a1c2c3828abc8fdb054c14847e5804a06fc0a9842905a20dc40a7882a8d970b441b881bf00d618ec01281530852053c20c86cb0fca0b1c4ba808516a51f960a98419010a1b4a388c5a3218a293a369cf551a923902365c2af0c9e2f2c0a98705141a0d147aa82af0c9e2f2c20c82c7010a2d4c4cc46c981e2120c1b2461f8cc619fc6ca897686cb06fc0a9802501e2193403582d10c761b245f2867f08e22dfc50c434b8c7601ac0df8d9502a6187c5188703143213cc50880d104c23bac1a5836513d9187e33f866302a610a420c83e507c6009436289770c9a284427e80d10e2e3bac0a5834b1ba227b2301c63b07ca0f8c38286030c9a122427984710cc619fc6ca89448c0706fc0a984190c06086e042821a8383070477a4603837e054c214841909fa180c7678153085200942b987170296374430f86cb138603444f846cb868a2f6230fc90b01a2245a301c3e507c609842b986631b2a1b122b9ca5101a227a2130c3e507c635fc5fc40cd8c7606fc0358a29047213cc524815305a210a41f283e3004a0abc1b8814f140a0d142b98261117e03346bf86c51dd5098632782af02a610641f283e322b61b14042826086e3193c34283710d9515ce0a98a05068a3d5427ac419058e021427a428f9492054c01289e101e2034414744f794920b440df8153004e009436489410c9e2a344f080f101a207744c88381838a3b7a147cef502a610a4012814f038108e60a98429083200942388a790cc6)) (q (ReplayFast.packedGroup 6 0xeaca2a41178742045a1bec0bb15e50dc611791e886a719043e64295852a14b20f4c3df03d10d3621c85d2869701242b7432b86ba246a190c44f0fe50c0618e873485fb150c9e742dd851a50d20e6c72f03990b6e321890085a3113c24840598d26016215cc2af267d0ab69ca92a6855700b496f427188364bf211cc4d122c1079620d942083c70b949ce41698ca2213a07bc2410571033e1f283e10ce5024e5028ba51321016602c80cf1552033c049859b12b5024e076809302d203dc035801b08420f8414b88d1165e414c4c68b6f041e17fa0b4c0ed00562ac41d0809307ae03de2cd87a4819f0164076802b07ca0f8406789890ce62ae42c78aa4819f01640678b2101ee257c2c7895681ef2c842cd85931539033e02c802b1572166c4b3405981da00ac035831d01ee12cc02c848509ce25cc14e842280b303dc25980ed063a1984015806b00b22dd41e982e9074225dc32284e681432f5c4a9893b038a24ca02cc0f7096603b4015806b07c2028406784e714a227a494488a1095a12e44b38aa514d2231c1808058814303b418e806b07c21cd40508b2f0152382a050c0ed01ee0c7439a866100d63654343816903c612cc050845d08450286076831d01ee006c21082cf015a028440f82d083c7006c3144169896601ac9448297084503de07687f501ee03b418e802b156219841d083d31b2a1a1c2148419004e13ec1b8869b25124a1c3a4864508520f941f18025210a24340a7829103da23ca0a3c239147103de076831d090a078c0a389731312079407b4147890a365433080ed005601ac215842909ce27a43238169028d07960fe80ed0832009c4b9829d0eae076404182db10cd078e0768485005601ac0f1846d07ce139c4c48b210a99078e076802b08060adc242806b004e0f8432384e71312076c4a38bd727d103de14e886281db024c0768093145218ec0158a3101ee2dca097c18f08e903e61f08f7481ef2c840f140ed890a287403580ed07ce2842076c485143a191c4298599128503361cd831106d20f42015c0930c761b540668bfd01da1bf4514802b0c761bf40c880f707362784013802507aa0f5c1b583190636264447b895f03ae22fc07581bd153503de31d86fd140a064447689e1069a0e5431e82ab0cee196c1f183e1132204bc4dc839d17ba0a4c54e82e305fa0c6418d80f704e2257c45f879f0bae079442486df0a9e141c07c84a514c504be31d86fd16f2264207bc2fd06320aec0de895e80570334049863b01da1bf451486d517fa36545ef802702d228140158375215a0f5408b829d0532194c4c88b2f0eae07645e7402b862205a431d86fd140a10a401288f7029e06441eb88ed073e00ac49488bf01ee04ba0c8c29d112105a6188839b06d20f4a097c67706a60cac09781910f6a14443be8a6302d213ac2538a48822f10ac21482f30736051a076c093145a18ec06686d517fa045c07682ac822f045c55080cd17010ab60498a2d0c76033436a8bfd1b2a10ac21483e306320a6410b860707ae0f54179839b0641045e0668093145a18ec36a8bfd07ca0f842c180ed912a0bbc1718844819f12cc15780ec80b301641f68116819b121406684851b2a0ab436a863b0dfe0b7453684b301da12e424289d50966009407784b3147a22cc067830300d612b452b834b116e0fb420581168697006c1f081fd1ba90b7631d86ff055a0df416e87f514710b7625983e507c216644a386730b162902076c661085610a401284b90c9225dc348839b06d242b40768286855b1b54049806b0c760d2c2598a11090a4562049c06b0c760ec404986d50e020d2c41584b3090a045652683e71521024e0498115156a18ec1d882ad0b362e2a156cab50c760f941f0867303c7163c5c24115890a024c066ca9100d60f9c526864710a624da049c63b0e1a024c08a81e3055a2f34066943b0c26214c27a42ad83c6024c08a806b0966121427b8bdd09ce12b41d585e92876320c37b86130d16141c25c885303ce0e3c16e8947148222ac51a82ad13e10b761f38953150a22cc52b89fb055b0c1c0f280f907da0ab416e44f7890a0dc60e0806a83c7024c08a806b03c60dc425984f70a061214273450380d6320c24281c10bc6140c1f3854d92a6164c5424503971a290227bc06b2512139c168861310a5139e54a83e714a10dc631d870d00d60dc431d80cd09ea2f320f1c093022a18ec38681e3179a033427384f589ea121453644f5929e2c842c68a7089cf18ec386806b06e34a244298a6d0c8e0f9c51c41e381260dc40f14485a5122ed20f1c1150c760f941f18b65136a249425984ad071a291452f865f06fa2a24944864512b612e4842830703c60a0445d8a01055a0d1c49c8dcc86fb0f9c03543718126045403584b306e24a241be842390f60e061f3888686fb0a6c3ab860686e3006c3148b1e851f260c1f3897883cf247c1f38916822b18ec38583b10036108447b8b730c5620ac147892906e20454502868b12ba0e9ca1d851d0de627ac0508a630bc603ec5c281e713220ec441583a70d162dcc385907b067a0dbc0b989e105fe108c44881bd0f522e2a08ac63b0e1618ec1be81150c760ec45b98891052a181208ac3b102290df641583b116e617a408a43718c762dcc1f283e10cba197c5c28a630bc6161c28e82ef0ded0a3e31d882b0c56) (ReplayFast.packedGroup 6 0x2c8414cc58f14e10a2e3258bca812f365404b862b0e1e2f2c326864b0101025e31d8715012e0c1c185830905fe257c55a88bf13c209d4502867b068e0b643de8801202e292408081d5132206a454642758cc60f941f1868b210a160c32a8080812f18ec38a809705b2402c1de833f071a0e2c13a89bd120e267c1af868b0672234a13ac63b0e2a025c16c83bd071609d404488351012402c03589a5051643ec487854d211a130a145c507080e14fa13ac33f17a1094e46a821f9642153a04bc7bf105e02245908a9d00d60f842c983fd12be0a6c7a340898c761c5448c80838b1e2c84550408184c22922035c08301020224035887b1b2a0c7c3268bcb061e020c04b863a811312cc307406b88da020c0358081043e12e40448422843f020410f84ad0112020c1c0806a81130c3c041863b01120c7c3258298843f11b4041860f098107361f388b283230f945ab408381020c7c395888c8103020443b8027003600949568083063e0b5438786288107020c18f825309f221ec1f283e30c761adc355819110de0bfc0e6834110e60ac410f90850c5a217c44c86670cc221fc0c98890839b0c7c04186ab0d6e1afc0e6425381060c7c214841910b613f432682530c761afc355819110de0d5c0e6cd950399064618f80830d561adc35f83e507c60abc31682e70c220644241866127b90646214841919a209d2041c41901060c7c0c8828b0c86094c31d872711190a2e013802500364ab4040887704f60c7c448870f0c760a2c43782af0c9e2f2c3a084f509210a2e040887711220c2c387831f24da20dc849900b0fd2217c439821f10b60d5c16c41c5932226644bc890512f60c2c0c94191838a0644129c2d51105064631d8191063e22343938890832307140c8831f051618ec6ca825302a61a4c1f283e30d7a1ab46c48d911ade367411880311375094e0e2828b0c76365418f886706da362471e8f430c46094c7a7436d846235bc71f86230492148a145c6690515071618f8643038a2244441863b01021c3c43b41c58322071418f864f10dd071618f86b90316190c44880c9063e1bec325862f010249b42888305105a273449081c513060d5450e41c5838a219a187c08110ed0a2e040831f0c3e11c20c8c1911b2a009c012801b255a0a2c16a863b063e10a41f283e308421ab45e589e3113213dc6cd42d5810221dc18f87070533187c44c428b810221dc18f86b90c8618ec387889083230c7c2148025226a06420e6c027004a006c956831f08520f941f18421179618b444c89e309ee3d720c8c6db10b5032e075848881030c7c145887b0c9a064442d80cb083202040e6836d10e6219c6ca858b05320f5c1ce822110d50a661bb82e7063218748f38768839b0f941f183d5039a0a6431682df09d50a6617382f3079d032e18f856f0195073621480250d0a1aac0a786da81970c7c6ca86650c9a2f2c44c830f0842223414c8d95063e19943268bcb039a18ec0c883e5004e0f8c01287031122198424284b70952175431682d51cb60284075885709ee21bc42d80cb1dc90c3e44181cd839a064418f802707c60a6433284f30c9a12245f28377147e396a0e6c06b05160c7c1f1801b148a13cc32684890e9614b20c8c31f00360de432d8d9503220734597830f24ae0f4c18c869483230644441465b83220c7c3978882861f0de4215842908320f94010842105e60e6c1cf8e232319064633b865f165e0c7c1bc8665146e193427c865b030e0644394869b1122032442b886f10e6219c187834911791a6e18f837923910646326865b06f210a431d83d5115e1c0c18e81911551197e18f828b10f6039432f469580c62c7a33bc31f06f20a2c44c87190cfe268443d4665851621ea32fc64d0cb519763268bca8cb70f8c27c84888c6f0f941f18b9716b21994319864b213918ce1f283e10aaa15fa314c64311210a2e446831f07ca0a2c30cc64b16ad0a2e236858b0c1e22441458597110d183e03584850845162e18f856f8e5a223227bc4f70b150a2e431828b111a0c7c14c872d0c090a2e431831f07ca0f8414586730e5a2efa145c8630aaa2fbc1458319063e1c641eb428b88560f9421083e105320a2c2b746039562176454c45b98c661442275c2e9079d0c7e18f84ea8a1326ac39b89a289ef141c28484f710fd163631b85108b17143442f45558856008400d8421004a0f840fb85550bdd161e21583e5171e075432987b28b070f941f182af27f515e64ba835912d915ce12c825f1d5115be33985f0863f223418f88948abb0b949354511860a493c93644f787c60f8408584a486130c3c1848a28872b18f431889e0863f0e541f283e10ce6365436a842b003610841f08889163e019427b8511063e17d443585d926f63f742008fe48a23222436a83e3003610841f0885f16820e4c43f83ed0a223f6c2038fee89ef198427b454f80b62edc45b449391ee163c477439580b2153c1ca889900b21c6c249889110ee21ac2f0835d10cd13de2c78890872b13dc210801b20a607ac1ca88988a9f1c8c44c454d81da0f8c1f0810b094a151c988402b80b200ac55e452d87c2382a281c42b08320f943228bd289ef13ac44a8059111a13d620c83e10bfa2c7c4338083041e17fc5a944eb963e006c03344918cd20f941f085fb0afe24fa176c3e51745078e17681e2872b))) (q (q (ReplayFast.packedGroup 6 0x131429a8547094a0b9417882f5042e4a0434881e7011202144aa849283cf0c9c1f08331022f101c0f3408987c24dec7058419031646dc13b84071eb215cc0444099885610a420c83e507c6194424480990c5a4bec2a482110d22045c39e421b87c24c840358e0b00c21bec2ad842b08520f941f18025019203bc075846d0ca2054c04c81bb042218b434881171732086c6549449172216344f2835d138d086e1f087d12605045e1b58117079d08560c8814700b60f9483583d907c219cc040806b08560f8c2108e0b0c0226b403082090bea13042628547287e12920f3c3fd1dee3fb42858f288353009c0d441cd839a251a0c9ca29142228545188193122507364af894b12ce240c0c9cc3d0325051e0a38aa88323016c040806b07ca18ec015864b03222dec6ca81cd052e0c641eb83d505e618742b541cd810206446ca86370055064602d80810056192c0c8405b87ca0f8446a805b0a9e22dc339859512bd04064be85f2811326f428483591339020e0e688aa8103020c0448081085610642e583e101f32e3c7f84081842a02240408d950cb9025e0f68130811302246ca828a8113020c1f283e301120adc07c8101012e079c10a8a490ca242141bf42158106051e1f283e10b36163c0a3895a83cf020c07c8101144a020c04480f90202025c5568641067e2dcc17f8aa924da20b44e68801069e24840dd846f0c1216c41ec41c3856e0d8c2bc41a983ae0f620a3c673153104063928059155903e60418aad010629d4044863d01062db431d874315520c1448c882d139a200404b833f07960aec0dd806b085610641f285d10f662dc43288085148a0dac3db8a00812f101c0448bf11eb1022604189dd0106194c215841907ca2f4a041cd9501061c8c02c825316420a2c550858f1569020e6ca80830e4203b432e828b043e0202041c30f010602241ac8347012e278413a8a04812f020c187808906b20d1c1ae896d043e198c2c1868b12e102260418d95061e0b5431d8715012e03e41ca810103860c2c04488e713a2051c30d81a913ea10a44e68801069e248434f8565019229b432883ba8353186c6ca866307ca0f8c33a8306828f0c2c9368215105a273440081a881130c3c04b808301f204040e1830b1b2a0b5404488351012051c46b84e9080e15020a3cd95061e0b5404b808301f204040e1830b011220b44e684290c761c541ca834f124203240a384e909ca238c16c83ba828f06ec044882d10020e5431d87151b2a198c1f283e30d42182433a86790b6218b40a3846d07b2195a0e1cd9505aa0e540358a7911ee278427482ff038647341dc8929071a0a544dc41c385fe1efc3de847710020d4c0d4c34f0d42182433c81468203020c07c83951b2a0c3c16a809704f6198c1f283e30202079c4f082ff035228148428651151a070c1dc87bf08ee3ffc4c841c3874e1a2c187838f11c224a20d4c38b04362a3413081c3035226420e1c06b1086211c23b9093069e0af40dd81c3117e4a8c4af426185fe0324072876d117e27343de82bc84370e2c6ca83e507c6194431691a103760d3c4e6874d0f7a211c15e87a7117e138c072848883cf020c07c83951b2a0c3c16a830b0cb2040404180f9072a365418782d50cc60f941f1882d106e27344009093043e1944842862d0cea468435081bb09c60d3c24489c301ca0e2c15e88a2828f461c83192168203020c07c83951b2a0c3c16a863b0e2a0f941f1810107ce079c32b814704c2401484284e501122c4410d41e7812e0c3c04180f902020e546ca82d504f601ac0f3884308ee20bc14082ff069e476c49081bb019249b445f92a30d06257a140c9d113c20c2c04441e79b2a0c3c16a808302022c840f3863b0e2a18242d88419085213ec03583e107fa102c7ea8e0d098a01845f041e789ca0a6453c410194922c842c78a4081f3020c6ca830f05aa025c07c82810202051c1848a49061618c432c882d106e2004849828f04361a2c0f3430984c218d41858659105a20dc4009093051e405c10d867503cf0dbc19c91cd03cd0a3e33d869f04660a3a10dc9f107ce27ea080c63b0cc60f941f1865501d24214316821b0cea1b9437084e302020c2c202410181d2086c271827b004e2814546838b0c721a844239093057a22fc08081d913222a5c13f89b8850303e40418d95061e0b5431d871508521064280828114f223dc13a8a0504c22a34274838b149218e43d380e7108e22fc84982bd86120ee2140c0f9043d04c647183e711d503e60418d95061e0b5431d8715012e198c21484191642160c33a86e30d160a04280813101f1039e073821a826304c446589f6826318c41858089105a200435084e91196236a07cc6750ab60f6c53c88f7140a13a41c580f9117e0c241dc87bb0f7a1f0415e88011012248c3048541026211648c440f9953a0f8c00d84210726298c1f680f88503365418782d50c76198c2c186e10d161b8c33a8083012e0c7c14080e30f56257c1418990850328141c58a7904f60f8c1f088bf06120ee43de8801202e292407487ab0986257c252828122e226e218fc6630b0619d46ca82d5061618c432c882d10021a7c2d885b28107365418782d50c761c540418ab4812f025c187c59114510c1e31682d98ca2087e2cd821e85ab18ac5e5865d0c9628841f38a390e1e292204bc09714f2) (ReplayFast.packedGroup 6 0xa5600d90408523006c89b428f8036146a145c01b05710a0600d91c284f3006c8a7427780364bd213ac01b137d09c600d868084c3006c81b425380364032127c01b086500a600d8028846b057423a422389b64f2c2d6421f9f1e3e3210dc0c3250108563a9878f08c507e656f815083e746e489a41cd846a42ea0e3c6db1e4d04ee12b813a83534bec13886ab128a13f209dc329099a063c894875f0eea1e3c0d4813a838b11bc1ee87fb0f921f542788fd70b3e463a0e1c1530bb5070623784ec837f049498541bd8802101c7b240118b4a09641178e99099600449b541a9801e088a0c9d0dd026d03b62b081ff01d90646347833a828f0044992413586e211d2098c469250104862d284cb06521e5c0f4411782ae04d208ac7192329044e8ab88b481f308cc29140ed8b76071c1ac828881cf185c27040cf815a2b12065c01b017a00a2050ccdb19d21c1467540999c823dac4188ece812f1194233912f18d1024e380870516c1022605886a30169020e00d81f303f200a2040c01b0756386a035d335169d016e1248f9880b3093c2a8402b82fe2aaa00dc01b07c23d94200801b1ecd009e8248f4c804b0e8418e871f07a500860f585f08037016c035802100b2006c01580ed06020a74556401b80b6190c01280210036214c0348b1e804b009c02d842b0832009432186450ba5009e010802700b612dc02c866107ca0f8c6ca862d08ba190c08a40278c26009602d83230fee00861f0805b2636020433083e507c6006c705866d0ce218b433a80830c460224176809320ea19842158419004e008400d80250ba244740eb871b06de0c32049c05b05da06ec2d883e11c16015c37d806b0832033c0ea80610a0648fc38d88c926f6024c04b8abd154228b446185d91ba626f416e892c812f01ac04b809913d2276445185d91ba6267416e890a813318f41a7922d0d3d025e4e388a70c7a0c0c472869e8127024c51681c3138d024e04989e506aa2652049c35d0af102261f0805b2636198404186230ead020e02d83e107ca19b47f8856b0112020c38d8b8e810702241f2805b07c219b42b5866126360f8c3168e0b00ae19c437d808100d610ac214802708421a440498733013218042eb8097019e01842fa91f303ba0dbc16980c901d2045459f84e701060e448ee82cb0225025e1f08e0b00b6009c00d809681330f84705805b00d6009c00d829b012f076483a93e904f20282049c08907ca016c1f0866d0ad603e2044c3e11c1601aca0783e500b619b42b58ff10cc24c6c1f1862d0102006c39387130d5a1aac2aa863326f6180c044818b16e241d4146855f135d022603580a904e626d2040c05b0cc20f941f183e10102022432180930e4e4c6c31686230d5602642b581c081273654049805b0112190c040866108520f941f180250c5a1a140a780cb0d66117402d864308320094042809901e2025a065c05b01120b6c044809300b6190c04087b907c23d641fd8f568127016c0448643010219841f2802707c60f846ca862d0c3a0b6c049868510a6170c0ed835b01423d641fd8f9a812718ec02d80890c860204330842b085210641f283e30042108401283e10c5a2f2c30e8e230d0a053c16d8365097212cc07588f3012606fc1fd8ec11df2057c776408980b619840358089019600ac07683a1063a0c046ca829d0d0e0f4a065c08100b6198420c83e507c600941f0866d263618b497d809901e20a4498180cb0262156c1fe84071dee28ec7f640898102016c330841907ca0f8c01283e101124c6c33692fb0c5a15ac04c80f102620a44065c42b083210840f68a4312a902661f18025096e032a044c05b07ca0f8c02c802b01da0e8418e83d308ba0e1408a8647210902061f08bdb00b6198415783e507c60c5c04480810d5a24f2040c05b0cc20abc1f283e30c9218b4215842108320224521829100d602045b8809901ce04941a281ec81cf01aca07801b07c201a43d485871fe1026602d8649055e1984035841907ca006c47d805925f615ac09888f301ce0a6c034408985220204a07805b0c920c5c00d908114aa0a1a040c05b0cc20abc1f283e30c9218b418b842b0832020484082870112075441386a90ba5022600d90748103016c33082af07ca0f8c324862d085610a420c802708420f8430e8a430ba617442ad88c9090a1cc48d083830a0207549438327022d016e1f2805b0322051c04486190101024e74b8f58811301ac14d85fd07b216cc8f340818112051c6ca81910df6016c040806b08320f94013801b07c202640d48b1f247e01a4090932103ae15fc2b893e90c5e194410a873d0a8e12bc0c9908d03f6024c09485ff074a25a43b940938df610648db9131035606941c483a502e6024c61e8659106e424c0de8b31289106f649d896d138e345c1db4193839a064c0e281bd0b26276210ac01b00d204846ca806b0852009c1f1842107c21cdc25d88390a5e0e7c50b812903f6025405881a303cf05cc89841a980b6026404481a88133016c2d9805b0ca602240c88081085610a420c83e50042006c210802507c248fc70593210ae215fc03490750b060c3488f836f148644c455581ed0925022602d83e1264202242c181d5234102260a3805b07c2064410a932100d6382c0308419247e0f943398d950ab60204215842907c6086c04c914d0982)) (q (ReplayFast.packedGroup 6 0x1b6c0c38113022a009603a85f9089e09a48cb907b211e0eb482a8d9527fa1bac515819f0a420a8492b802518d64b9c874824d032a3d8a08ac09502290e5e13c86110b990d861ad8719032b0d845ce411584d2423c2fc844f232e0eb40d3810b24b1044e134908f0bf2113c8cb83ad00ea415403785a7244e365408a86eb02260eac9784115875a069c08492c703a6073c2e681150541025603a85f9089e09a48cb907b211e0eb482a80a70b4e489c6ca819b1e7a065410682a1079a495c0128c6b0a9646540ef855b084a139c05e80eb068a10340a9846d1c2e0e5c21e8a7f099202548b784ec872f371c1cb8e0689cf25540c5824d043e18521cbc23b072d10960538395881a139a126c9550316109203ac075049a0e546f344f9808e3f9a1cac24d072904ee117813a89ef1b0c2e944f58dfa2132279c68f066d13ae2fb80e689d341ec964833689cf101c6ff44e5880e37da25cc1a125d6113c2be85e7022512de2e7909925d90f862fc844f04d20f848479197075a4652252d2b9225d11de5828b0706822c2222cc5e7282d10864aa8ad6881f3cc4445940487c702d404c43e18bf2113c1348295211e14948cb43b98a3a152a126c075048710349fa42178a4e0fe204ac04f0bf209a48fe8095211d0726245851282cf02d42a58af680ef0594507407580ea156403b8f3900ee01d40b381c9122239120e4c0771ecd059e0538f4880ef129403a807701464b8c0de409989fe026a03bc407037a45e407b81bd00ee01d40b382430086029c4e28255211e063423a909f05a212740d382e1042e4ebc04c416780ea05760538f4481ef101c720407780ea10840de9179014e101c7b48f451c823dac957912a80eb124403a8aef00ee3a7c79c847501ee459c5ca8f491eb207fc1208f67006e158c0d881c904ae0ca4926878481ef01dc248807515de391407b89db02aa11cc2618ed281ef12448bc80771c8a3d9c248807515de11d474f84b91efd02060dc80ca80eb01dc24880491efa3d9c03a808122f20ee2040c07722ce3d242488f390ac6113c02481e71eb2273c25b8ed301ee3f5a03ac49100ee3ce47b380371efa3a7c722808108ea01d40ae8751200245e47bf408180ee3d9c2488f390ac639147be8a3b1da6012406581af01023d2411881ff20350206248804900ee3d9c79c85631c8a3df451d8ed3019606bc05e85a70bf2103c04087591eb21e240b3824d024a11da040cf391ece158c7be8d951b2e113c0248071046e1ec4769816f017a032c904916307f217bc2f8849d01010ee621c806d07c101de2038e9d092201dc036916707722bbc5ca828108823cd47a28f551ed607fc120812f11610f862d3906d089e0f842e9827107c50ee6248807722f2139422c8ca90b4e10e4036906d089e012484f82d1077113968bc845908ea3da45a18f6b200214521dcc49d0771116621c916705223da479a8f4508b23daa03bc40700ee3a72261c0b1098112e69339202855b15241564077880e12e4720849100ee2bbc23a8435089e01244e7857b1ed604bc26688a91d9e1d2c05892b7152643d203bc40700ed1306024874a897345e424840779d3a12448bc8076896f458c0654077880e3cd47b48e41005e3dac29b823700ed12962038f34892712ac84f449187da12160de8f7288ef00bc8d381cb08da2aba1f1c3e309c211946a744719fae1ffc0e0446388de29ba22ecd4f05f511660ff927b0fc21e74116929e88af06243f3885883cb169c22981e5049d10ce08482fa885709c485344298d621382211c5cd237246a2210c43509aa0a5208bc4751bce3dfc08b8ed284eb114c26d919720f6254202ed06500da4ea4159805d04e903de81f80f6883310d414a84d3060e17dc2b38569102110169228f6688030a7c9eb43fb8836172a165c30905950d7e29c8e7c812b115c0c6809506be145a03ac07508e90fb61fe883a87cf06540cc89ff1e7a4cbc8f043e1a3420f821f2c6f90506346ca188d1c87c713842ab846900510f8666c84e10c2e15c212ec25d23890f6e05f80bd09c1032e03880ca877b510c2f840e784e2039c36643bb9eb24d547a4434581de4f9c1a242018402379a1dcc557076f00a423480c6815702ac7be4201840608047c9401b852a006c52343aba6964a021d3c4390b4e44c42fb923f0d52512c91385cf250213740c2439588163d9a1c9c32f0d210e46118825900f21d643ce8805050a164c2ee438fa7364a1a1c6c48717810e2e509862c87131aac8a64381886a286a183c4350bee0c1a19cc5ab06710db62a584be86cf17dc8e043658a9242a21afc6d5232d0d5e90c91f880b714ec03b405980b2016a1a9c4c90a6e20a493d40f382f24cdc163806101e50d3e1f581bc868b4d948c9430988a60c2219cc4d9049d04860af8120863f11548ff431d8cc602f49c6907b210a4aec23093ac862f0eb48cb430f80da05b405e9153024645ac1938045240e06bc014430b89b64392184c4d90b5e093a183c5a7220500ae21b802a860b1aec3c58f108603133c22a824e85db0be417981a326c10b76410901085b31b043534173815205cc03f42d588a609c4165c453244e40f412742bd8bf21ac48e242bb9bd637a200dc01b16150ae600d85c08213006c08442b780360d9a14ec01b1c3503f600d80fc821b006c086429b8036299a14cc01b22d1) (q (ReplayFast.packedGroup 6 0x489c0da82af022a09a636d8ad6833f067c2d3844f04d1067e03a844f0b4e489c0cf81f383e60824108810f05f60ad49dc410f8092043a0f9d33d03b6008c0d980eb024644fa0cfc44f0b4e489c03a81f3267a067a134c29905c20bbc03a802504d20a86024826d09850a661d683a90be509a610e914503b6008c9cd849301d5008680a8020849b193484e410f8176127408e92c7021d07ce03a8025016a2b5c36d8747017a03ac4429068833f076c01181b30a0502b673e8ff71e0228ec7f340958b9a26849314025889e169c2fc92271b2a01d40da810b004a061c0c58071017a221404a80e901c60b3416292b9227a0a642e6842309fe450c888862d0d52209c1b6409580ea00940c38071031602f4085844f0b4e17e49138d95033e0e5c9d78075004a062c6ca844f0b4e17e49138187017a042c038819f072e075c44293f700ea17e46ca844f0b4e489c012818b030e02f40858071033e0e5c04a8153049a02b415181d7003222142b4866b036a4ae415c8505054a11b40858f590bf2113c1fa82db0bda13ec0f9873909f1093603880751b2a113c2d385f9244e02f40858397110a09a484782a11e7a0c6c1a2846d1ece07ce2ad87d12601067e03a8025030e01c40c580bd110a042c2fc8d9525e2067c21140ff9cea0d7c73b4025821603fc012410b8bf2113c133824d062e423a07fc30312aa01d40f98049014e03fc03a81f3041e0a1c2fc810a83e701d42fc82a70b9a15a40ea84e705ae07ca153c6111262083414bc2a703e70a8413480ac804b0c0c4aa80951eb2113c2d385f9244e365403a81f30ad200945678129052d052e95c814a852f01d40538ae2804b0c0c4aa80951eb2365403a85f9089e0d8c1348025211e465c83d835b052e0d841e9429785ca0f340d38dcb0182053a0f9cd9500ea17e422785cd03e6077c624820f06b60d8c14b92968607113c2d385f9244e365418182ef05c2099c126908f1e7a044a181c075012a3d6422785a70bf2489c6ca81b50a4a0c0c1be8115058a3c742ba913d04f229ec46c88cd068623745fa8719093607dc288437d80ea365422785a70bf2489c29280eb05a2047a181c0751b2a113c2d385f9244e1452152c47d2501098e89e82d12296427a0f1cd411a7a1c1468541ad8bf2099c8cb86e92149042e5c4937917d903d67ae8f630a760e32067d3430a15025606791790216061c36d8095015a13b2067c075019e15a4131810b089e025412685a70bf2489c07a8d95159e04a457140ffa23e450207ac1a5030e1b6c03a85f9015a139c28b40cf84c6113c04a824d0216061c36d85a70bf2489c6ca80752372146c06780f5041e08349e680ad0946078c29985ed0dce0f4c15240f580ea17e41be85cc819f141c2fc80750b9a113c12683ed122a068c30880f5094603fc0ef820f015a033c1b18ad1157e2b54564905d060618fc3f889cd0359146e2fc80750b9a061c36d844f034a0df4107820d015a184428bcac106c61eba1beca6103be24c4327915b054e45040564263821601d42278095049a15d40c386db0b4e17e49138d950a2e149428e85270a360124107895906fa144c2888263003e41e2293c0751b2a113c2d385f9244e0934292891518ba0bd40cf451d834a1472292c017004602ec9e681d7058a0bec13190788a3b4ec428dcd95015a21642898397058a3e74153451780ea113c04a824d0b4e17e49138d950a2b43d4978841f0a2a22140cf85128a2b02ec9e94513910a1442126c075049a109410780ac8a230bec89e849d023e043a285c0eb23d6433c0784501a73238b40b28e828217042c280818b12aa0254a1284ed8bf22b5a0f9c5f903e613b4060450180ea042c2808071089e169c2fc92271b2a02f444284ff075601d46ca844f0b4e17e491380710216140405e888509fe0e5c0eb832b803219aa15dc2bb19120cac66f834919e1142603880bd110a0454281c11f01d513fe05e92f109fd14062fc8267033a09d227fd3c7084513f620684071c110e5e106913d04a5031687582fa8183169c2fc92270046030406281d703ba4a0410693cd04c62b82085c0950bf201d4085818b072e13b488f84e715c602b2276c5cd03e61844106910e89cf15a40ea82d7054d07ce0f985cc872f042c0c58955072e025422785a70bf2489c6ca8075036a0d8c10784ec86c702b4067824d15920d8c1a48adb0f8a2b2a085c0752762042a212c5f904ce1092253ce8f2506280a15dc3b11a2e3222085c40d00ea01c405e8885072e025422785a70bf2489c6ca81b5015a0934273810b089e01d404a80ad049a169c2fc92271b2a06d408f80ef26d211f431682db057613ea16dc44f0b4e17e49138d950a96129c35486e107e6263c028906682170b34162899701d244f417d80cb04f2073c2e68423054e042c5fa82db0e5e12fa27dcb27161e0d8c1a48b4b0f8a2caa273c0bd1b2a045407880eb09560fcc00c8051279a075a1cbc071012a01d42fc840d1bc6012410784e7031613ec571911f062a443c1cb44fb80ea083c22785a70bf2489c6ca81b509db4a140ef81d70ad2008c95c814b0fb6067a273c075081a4ec46f14425a32e0e8415043aba72e09e2126c5f904ce465c1d082a4833f113c2d385f9244e06541338316832b450c89e909e822b02f403882cd058a4ae48b59135227a09e42e64095812a) (ReplayFast.packedGroup 6 0xbac04a82110c22077400f906d089e273c2fb8d95004a0d7c07384b901610d7e1a8844f00ea0c5c17582110092273c2f381f304123654012938101610d4e7ac8f5d06a6101c7e64351862e009417580b10092427c22789cf00ea08442d38277060648721a2c46508c212fa154c09503160aa21a1c10700510aa62e685f7004a0f5404a82a9050e17342fb844f05d600944e785e70bc60d0c37c895506a20d147a1835d17e61c145fb4351978e2f1437e8bc2868b09fc5d4870b17550d0e7b1814b0a022e6c2ca8b9e866714f455342a980ea0bac2e685f71b2a0254012844f07aa25540588333289e08444e785e70bc612e4044854b066a0aa47ac8f630ada4f62199c0b11b2a113c02481f300ea513c10882091e7a4a444e7431d889e22140a8907b09d217cc199826e862f513c1754303889e0a646b342eb804a02d215ac4fd05d50aa65788baf17660d1c5d842a1a0c221943b8814a81272cec0498b39166d09ae42e888f10f221543b88edc842f2c0433e8afe838f2b2c56c8adb0efe2b320d0c44f0333178c4e7414b9ea608bc7b1411d89b24d12088cb45169216e459340e5889e178c08883f881c3113c2f1821681772b6c4d98ad2813b06641364095817601d404a809d0bee039401282cd275e073c26080490162018403781a10052152c0708e18817701d404e804901ca02ec08e818681c71f8c6878d430e02343205dc44f013a01240f980950bee03944138075058a0b346ca8025036a052c0e386db04d6038c42c80bb265d09ae22780b1011201bc13580bb8176144a0f9c66725c9071e03a82c51b2a4ebc10481948297012408ec0cb039e4eba072c09d004a039415080e5013a009408e81870332130a08ec09d275e130403a8061268603aa07ac0f51eb103962d3802500ea031404e80491b2a07cc0c38071017a032c44284a701ca04749d790eb265d04766ca8075013a169c01280c503e6061c03880bd110a077c1088194818b113c97589c8813b01d4012811d058a0274029821d14c1027604a85f7023a209c03a82cd004a02d46ca81b5013a0bcc46280c501c6061c06e80e925724e3419985e481c7052c18140c5804a027446282f3012a17dc08e882700ea0b3405a8d95036a169c1d683a5018a061ca0580e900e241b42e386910bc9031618180bd2572053a04ec075023a0b1401280b51b2a06d4062855d039e087406581c705ee02740f5818703461b6c56382a904422b2a062c0950bee04744138075058a009405a8d95036a113c2d382b5144e272418b818701ba038c038888501890c5e05a82a9115a0c0e36d925285eb165c56c42b58bee209c03a82c5004a02d46ca844f0b4e0a8c4e482b5030e037407480e300e222148a182fb097e065c2a542b5816a01d416282a30bee0f546ca81b5089e169c4e482b505ea15d436d8acd15960d0c0e342f5858a0b3405a83d500e202f495c8885226a053c13782fb20f6065c2a582db1ea6109c0b3821f25de03fa0b3c54b016a059c5998283161d0ad616282a31b2a0ad40d182f503290ad67ac8f630ada0b1416683d500e202f495c8885029e0bec83d81970a96506a151cd95089e477c04e85e72305047603a91eb004a04744628075016a02542fb83d51b2a06d422785a70546289c4e482b5030e01c405e888520d2266c335854b05ae13ec9b4831d271a1f1416d821f05d74e847f342dba74a2cea16bc3951eb10ad605a83d5055222b436d8acd15922b2c1dd834107290aa619b85750c26052e05e814a8547009408e855d118a0254151866b03550a9e5998b1b04fe2c3a151c025016a11648ef411599ba0d246774095812a130404a8049004a169c2278115053209b405841db8766342a08ac075089e169c9138095009204541048211213e127417d90d126fa12a41a84115a75e0252084c1090692492a084cb2306aa2ca204ac109089e169c0128075036a045404a81db059a037413ac1870532489c9c6833309d1076e03a8025012a23140ed8023228a045408481b5089e0a8c07782750962427a151c1870b4e0a6491382a30be60e8c9c6918d0c9a0fea151c5a70dd241ec376918d13420fea13ac025012a169c22782991ace01ae05788c500d5025603a8025022a042422785a7244e06d413a809501ba061c16693bf271901ae0358afc84eb00940848095030e01d408a844f0b4e489c16280e901ba0b34038813f110a3cf42e6826f0bca19fc8cb411585d60452126c1f704de17ca0cfc44f0bda093422f83f8812b01d4084844f0b4e489c01280b5030e01c405e8885022a0254513819f023e03ba0cfc187017a01c444281b5089e09bc8cb827520f60c748c6864d245e372a04ac075004a04240c380bd00e2221408a844f0b4e489c08f8094822b0b7c10e933c812b113c03a8109030e009405e8071110a04541379197023a15740d586eb0dce025208ec1df00e9045622785a7244e01d40848187017a01c44428345027a009405a81b5009e503487b85051e7a01d41a28187017a02d49b4847d0c5a077c18c85cd049a1aa415481151eb20eec5848b2506922ca208ac39509f6087c9d28b5e8213113c2d3802502120a646b384c30229042603a819f089e169c9138115275e0b14157913d039e4cbc08e85cf083e02ec08490ea822b009405a811480431574010821c822b01d40cf844f0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x38a069c5e927f2372a050c50525121fdc6db8a0a813f10e403a92eb0036013c036912f089e169c2e8830304e20f6c1528885143e09e49fb405180ea018c2b48025226210e403681b5089e169c2fc92b71b2a489c138809b0c5a42640c280bf00a20b1413c81ad2279014603a806d0ad210e422792b704e236540da85a70bf2489c31680bf110a44bc23080ef00a2094c212811e80a3113c2d385f9244e419400c805103ae4f3414686e9232d018e012843900da44bc03a913120ca113c2d3834d21ea173c34982710bee0db487490a7118a0eb48f581dd0f8a03940d9906924c6169c2e785f724c243d40a980b3030a04fc130908f0a96179c1a980d3062e027c03180a106aa3422069c0d301e21c3c3818c9f19c20d2467940f1843e3e12069c0f100c604541d980d281e3326c6488341190d027e18b809f0b1233dc1a48ce2813f33e41a48ce680c708bc7a94025889e0094031809f01e203d40cc81890b8617dc1ea90e7223e043a0ccc04923ee439a0c4c0f501e22ada07ac02501ea45dc0cc4131889e01240f990d1005204c489740f581e2027c024807500c603d40ea911f00d103d6078809f00ea018c2b48025036a113c0cc85f70b8a031c0c480f5038f4a248634199889e027c02481f300ea018c01285a7016201bc13b830305a2061e094810d889e01240f98069213e0744086932e81e303c4012917701e2113c04f8075004a169c5a883cf04224eba078c0f1013e01d403181d5275d043e2fb810e81e301d404f80f10092018c0c380cb03a24eba078c09f00ea018c2b4802501e217dc2e189590fee03d4087c1a1062503d603a81b50ad2113c02481f30b8a365404d85f701621b6c14a801b034206442a5835b01e903c604f8025098201d4942895901e20ac46c7835b1eb103c6087844f009207cc2d382fb060602c2063c44f009207cc03890d10135027e03a80630ad200940da85a7018e36542e280f1018a026c0c4917701e2018c06385c30b8a17dc03a8569004a066414382d303a60b940e380af013d071e037804f076e0a520ccc0f10fce018c06385c30b8a17dc01285b105d60d8c897819105763d0c5668ac50506071c9448ac281e3009406385f707aa03c20a6c8650f46218413e8868821336dc07340f1804a169c0628063018e03c42e28d9500ea15a40da810882834a2444740f180c6031c2e185f705d603c43308663012635b42068dba81e30bac03180c70b8617142fb8d9500ea15a401281b50136050400e80bf225e4a0434480f11b6e4a24189414180ea06d40318569018e17146ca809b05d6170c2fb802501ce03c6413809f8db60e5456d8acd013e2b62073c0f101d60b4483481d70032124a063c0c7031600940a685a7089e2d4450b806300ea0acc066819901ce075c00f8140833301d406385a7089e00940a682b3019a03745a8922700c6471420f83ab00ea031c2d3844f004a053415980cd01ba471420f888525da02d45a88a17244e018c0eb80ef00320a940c38b5107aa1b842f98691027a358a06ec0dd1b6d0536063818b018e01d401282b3029a066406e8075058a113c2d3922700c615a40da91c5083e09e413a913c829b05340ccc02500ea0acc0638075036a018c2b4844f0b4e489c2e48108829b0b5c15d91c5083e4bb4012807505d6031c2d38187017a04f4513831c8297037413c414180ea113c2d392270ad206d42e482b905aa09c41ed82a501dd042604d8186818f0bac063842081cf0b142d3844f16a20f3a066c8c506320082063c07500c6009415980c705d609a2063c44f0b4e489c2b481b5257245ac284409b80e2129204ac44f0136147c1514063821201d41b080e7012a00941af81990316012403182d30c2e18441438363089e42ac0e78029019a1f9c0638107158a0bc41fc814b07a2178c04940cd839e0124031861124660a1c1b1844f03e60a2c0d08141019a0e7c0a64199812a039c1af810900ea0d8401281dd05ea062c0cc431381260f320ccc1990b8e06841ea83fb08460a4421542f580920194258834a83330f5422781990283024c1d4406384220c54031410986c20c4c012809501ce0d8c227835f0b8e09c4853912f0d260bd483085a7084e054c0c4814104c204241a9442786be009417a88c5012a039c1b183130b8e44bc1b08075089e09c485391eb01ca0eb483083fb084e10ae3f38acd15b21c1456e4427812a039c1b0802505ea4184189835f06c6113c2e38271214e0fec462912f00ea47ac07283ad0b4e0984211c9550a96121c56643fb9ec614045668ac906aa2b121e6cf6302962c249c88b16862702540c5802506c20bd41d69061012a039c2d883a9012641ec18987e7038d0c4e189923302990eb6168899a87533d8c2808395959a2b6c1ae8ac4862723142ae844f00ea169c0629233029e008c0ee8313077e0b4c82b8d4f03d6184c24c935e871b2d745ad870b16690bd6012809501ce0d84227807505ea0d7a1becb090e162c5a1b1c07108ad0bd61ea895503162b345618ad510b20d8c1b68adb06b22b2414382f486db171c21581de86c73d0c1018de28213042423b43618bee0d7e0738095156d0656168819481cf039c04a82eb0092427c2588061031625544c943518e7e1d0c3748a76862f32346428341192d0aa66c78daf081635a2073c5a705520d442e38075062e) (ReplayFast.packedGroup 6 0x3ee0d28d371a4a339460b8b6701f60afa035c051004a507c15a806b00ea365422785a70bf2489c02890f5004a0af49408823225e11a4061c44f0b4e17e49138d9500ea042c1cb829680d717e402890f5004a507c944829680a301d401280510d86172435e80cf0b8e10e42d380c3232a0c0c085806a8187113c2d380510b8e489c01285c90d621b0c03a81b503ee030c154862d092e03bc2ae88c5077e47ac1f940ef94c20fca067c82710a6077a061c5a700a2171c22785f303ee489c01285c90d621b0c03a81b525b6099c6ca913d05f618b425083f2813f027c0ac815515663bf204fc0ef0a7a14ec0b5907d1545014603a8025013e17e406182c1019e25cc2d3809f0bf201d401280c3019e0da41ba85f7104e0b042e28d9500a210e420d844f015a443c0a780b501eb07b492940dd823609f45ea8b16819f027c2fb80c3104e009403a82c1059217142fc8d95087206d422780dd0cc617a42f1895d01ea231445c80b5019e0ee408040cf81e2028419980cf06fa2c52080cb1b01fb2c3c1108b2a81eb198c2278a6118960fe424e849705f61bb431640dd813e17dc2a5809f00ea00942d3844f1b2a17e406182c1015a17dc413843901ba3d4c078816681df2bac71c81551d8d03961d28d6681bb1be4071812b01420f941418d0f0e12347a061c09f0b8a17e42fb807503be2314952809f0bee152c2d3844f013e36542fc80750b8a00940ef85f706fe257405682e3070e0eb446291eb00a210e405a818305b644ec7a98d6301e20a9a056c8c50aba087480a81eb0be9028607285390a7a3f1204fc0510836107c03a8025036a113c2d392270b9a15a404f82af0582074c050836916a203f489e8029015a037406183d681cb3f1c29d8fc281bb0f2c201854b078a18940b484c4815b169c91381f70d22086c17d40a180ea00942e6809f03a6075416082af0ab6113c2d3922700a210e420d841f014202b4061895d0706060c13182990dda07e2061c6e10dd24a0489e80290186119c22e40bf95fa039458940ad855e113c91381f70be60adc056873f0e7612b404c83f30746005c0968382815b209c68a8f53015a087c0b340a180ea173404f81d508720a5a04fc025089e169c21c809f0552028406688c500420e1c1bf82e30f0202d4513826f087202d405f80d396262cd413f8b1c817f034c20684e4814301d421c8051013e0aa401285cd0ad2113c2d39227036a36dc06e8b51017e02841e4826281cb09f458e40a1816a0f5c4ae838501421f6c8ef85ed282d02fe2d3844f01ba2d4421c809f004a0aa491381f7017e0f2404c40bf816a152c05f40dd8872027c05a8075004a36dc02882a90b9a113c2d3922708360e1c1bf8183065a04f41988a27250209344ae80dd227a125c84f40dd93521c741928497096a11aa069cdfb08163ee2067c23101fd027e03a80250b9a113c2d3922700a210e420f8d95013e08340858397279a44f406080c3020a060c9408e43070a0e1c3458100817f2d1c0788b5f0dfe2d72050c18306d64e3204fc2d1089e00942128d950b4e489c21c8099078e0a5a04cd13d230a0bea028c43900ea00940dd85a701920b1c0288d950bee17e42e285c70a9602d48768e31018a0eb42ae88c503660bec18c837f12ba0b6c078811080a3009403a841b036a113c2d3922700a21b0c35885c91c624bcc011862d092e11f4235405180ea00942e6844f0b4e489c16382d101420acc0288b51019a4a1c00c83f301323a3c18d810305f502662278075004a169c2e680a105660144066928700320fcc21c80b509522d6c2cd8afc80a3009404f8075083601442e680a105660b442b482c7036a113c2d3837f01322314010899b20d2033c05f80df210a131439d854a819f01d42b48439083e06d422785a704a607bc067874312ba17bc1f78782819f152c39d847d210902660128075058e0dfc21c809f083601442e680a1016a0acc168844f0b4e489c06e928700320fcc06784b102060264257874312ba4b542f940cf858e10e40f784a9054a0c94197849d0c4d02861688075089e169c9138439083e042c6ca8525072e4a1c00c83f3052e0f1c0ca82fb020643aa04fc075004a106c02882c701420e141c3839b013e17e42e290ed1c620cf42ae83190366189a04fc075004a0b1c0508385083e106c02881b5089e169c2e6809f0ad207dc44280bf210902860128075058e113c2e480ce813f113c2d39227004a01d416392d1070e027c0668108813f009403a82c7070e0e141cd92d10a4a0f1c08981a50a210146227930902de4eb495d916b259612ac1f8819524b21f6a012c075036a113c2d3802500da10e48329131225e0144024940903e6027c14881e509ae0c240c284b7250218b41a682cd0c9a0db40309262813f009403a906500a25024898843900da44bc0da844f0b4e027c1d381850a96031c26f8569096e0d341b6864d0c860184262409f80ea41940519409087201b4897844f0c1a06440d2809f0142471491f81a124c2113c02481f3139e0b444ef85e7075e44fc08640a1889e01240f9912f04e24a04232909e813f10e403685a7069a13ac2e740639dfe3fd42318fe080a301d40318569004a10e4036912f226241940da844f00a20174059804f25d6006c04d81850322027c2fb85c324c2034c0a5854b057602847ac8f632792)) (q (ReplayFast.packedGroup 6 0x113c025941f00ba0aa400d80af003202842e1802112e60f5c179839f093203042994021a83e169c1738319018241b4495814c8033009402380970096017403a82a9003602bca0f8569003206d42d380510fee00842e184991a9e0874035912f051e0304049c0931b4101ae432887510c202541418f5280a3006ca0f85a705ce0b8c17082c1018241b400f886510ea09bc0eb889d13363d4c44783b50b86222a025c019012e011c22785a7083610e42e2804b16a201441eb8725028501462d3844f00ea009404b82a9019a2d4400c8047058236dc05a806b00a2088c290819b049901ae19592868097113c2e280750872172420d8569008e01ac24c8145012e0aa422785a7008e02b46a780b5043a1fdc1c68f53009602fa056c2990dde14ca025cd4f089e489c17d88b9009617b4126406b889e011c03586e70836050a035c439012e00942e4807505820e1c1bf82e1089e169c2e285690032011c0da849900d6421492c824c80d702d49a5818324e212cc1c682b48033025c0238075004a06d42d3801900d6173c2e98d950d861ac405680bb818a18b2056c44f093e135c295906d0a520054070406b80ea009400c941f012e011c02e82a900d6006c05780a1015a0f5c179839f01822062056c5c300360a4422785a705ce0c6448a80c10a5e41b42f4814c814315a40da844f0b4e03342e882cb06ee42d202ec07500ba006ca28406b808e00641488075004a507c04b82a9016a02ec056801b05da170c03a801b0b4e030483680a100d6219443a82ef10323d4c14f889c80374bac00d40ad80ea06d422785a7244e006c05780ac817701d40da85a705ce0b8c170801b015e02b42e180bb0183135c51740bba0da01ac432887504de22747a940ad8ad2169c010c88b0595006604b8047004a01d420d801906ce008404d83d7073e206204dc31923c1008600c8075004a025c21c82a9008e279c20d80210b8e026c05088c5103243b40ce83a503060e0a04dc44f05ca0b8416091eb2692179c2f192a111e244ec0d140218872025c05a8075004a0064154804713ce106c0da844f0b4e173436186b10c5a127c6a7852b0532026c01082fb21da065c028409b808e106c22789e700ea009404b8439055200642e686c3036a1ac4316849f0a52353c05a8367013e4784160906923d612fc0cf809b01a63d4a050c44f227a126429580e10a51027e41383ad03bd026e5a38b5b0e1e2cd200cc075004a0aa402389e7089e169c2e2809b16a2006424c8046813717242e28075004a0aa402389e70836107c22785a70932353c295852905321bac9d582c103a610ca00cc66b27261e0c00c9312812f011c0128075036a113c2d385f91b2a489c04b82bd21ea4a042b4849f059600541f9409780ea011c6ca8097089e169c2fc9227004a026c96d810b2725026e20f8075008e365404b844f0b4e17e491380250b92042c04d83c72725026e085844f0b4e17e49138d9500ea0a5c06181d50a4a0e1c0608182812f113c2d385f9244e01b421c912f0612291c87a405183da060c56b4047804a0144a0f854b008d018e22782d107e20262023c05101f6026c0318075004a169c023806d226232a4a28912f06f20d348e285691192505c92c85e708ca423c24493db0989011e07d806300ea0094028941f089e169c15480470ba61ac41bb83c5015a077a023c075004a03ec154806300a2507c0da844f0b4e15a420180470d62170c1bb83c5244e2d4406681d70bde18b4126801f012e0a542309031097d011e01280fb00a2026c031941f089e011c02788ed07c5011e03a802500a2507c0318569080603ec154809b089e169c05781a5008e027c8978373014202ec0f682c7021202b618c80ac817702ec6fc821f1ff102861b98403067e175c56980d703da0da434783db01cd011e07d80af00ea009402891c5283e018c2b484030ab6026c19f81bb0bae054c1b5837503060324081912f06e6035c07880a1008e040407f87d108da0b44262831b20d20a4c06e821681af2d345a48b0f16562d2c06b8631109a3d4a081c88f02061634436409f815e00744408859013e0b1c07341039212224a07dc063004a113c2d385f907820f1c6ca922704c5018e0128051283e152c031409582320ed40a0406380a2018c04d8095004a0144a0f82b4813701d401281b50b4e01c489780c509ba137c15492b9250213da04ac06300ea0094028941f089e169c04d85cf0ba61b0c35880cf01f644bc27084651a9e0d1483491e103be29841bd83f92262178c08180b50129040e0578abb274a506c3878b6281f7007c3d081d9118a465204dc07500c60094028941f089e0fc404d86b10b860acc940825d225e119423084bb252612f204dc44f07e201d42b48063004a0144a0f8d9500d644bc04d8ca9058e0dfc347895d016a4a041ed809308c2282c3fb409b80a201d4012941f00d644bc031809b009e4964232810709c209e4347837e813702cc832818303da2b6c569870d159901ae00f8aed1049018e0128051283e152c0288025283e0ad403a8d95089e169c2fc922700a243d401282bd250201ac036912f08c2119426392b722620dec0a99065195206d42b4809b0d26156ca0f83e1037603ec031844f0bf2078c8ca82f1084a49a41a240fb8d26156c49e832301f6018e08080630a723df2080cf8f154d) (q (ReplayFast.packedGroup 6 0x666ca801b0032007400f86bb0d8e0f5200fc01d0036006495f844f002a01240f98075003210d40da85a70bae0f5419f93b3172a292c2b481c71e62501414a801f0f4602c49558893111e21941eb89730c620e6c44b84f510e1007600d801915de0074010806f00da01a400c80250bee0ab2012c021085e01b4037801d00360064058806a8043169c03a844f036a006400a8435009207cc711906d09a6134494085d2803b006c2278015009207cc03a801915de10d427181b50b4e175c19f93b30d8e2e54a0f8a4b0ad2071c7989405052a0694058887510ca223c449884b076a18c47a99237113a17a444b40159b2a014400c8021050201b40378089015e113c00a81f3003a01d40da85a7008e0094452811d071615a418383d4804b113c140801503e610d42d393b3283e028402e802480a30064010843505b2014400c8021050201d46ca8047089e00540f9801d15de06d42d3838b023a0cd417e405180ea0064010828101123654023806d00de02bc21a84e30b4e16c419f93b3283e0142023c44f00320084140801503e6007403a81b50d82011a044c44f00320084140801503e6007421a8075036a43d495b8d950ad2011e357838a8043365403a80190042011c0da844f0b4e02242fb8419060e489c0598569081d022603a80190042011c22785a707aa2e5452580b500ba00941738293247500962d3804707aa4ecc2b48a4b0d8e06d47988025280a0a4c0a6405d91da231418c90151779011e21a844f0b4e17e423990f5244e2d4495f856907a6083401240219b2a006495f801b00322bbc21a8075036a113c2d3805d0042011c711806f00da01a682880b11892217443892d708ea1ebc0c787ee808f006400d805d00d2011a035caef086a501414a9051112621d442e84750e9e1ebc0ad8359068e216443688710302209c1cc80e91ba20324135406980ea2bbc0108435036a15a47989405052a01b482880b110ba224c43a87af06ba219202ec01b0032138c03a81b50b4e16c419f93b30d8e2e542b480b500ba3cc4028940480bb1984331809280a306ec035889310ea02540ea886d0c7a0bfc47a401b803210d422785a70bf243d4913801a808f01d400c85a72766008421a90f5060e06d422785d3013e3654711806f003e01b405781d9118a4654150402185e60082012c1b505be0c4479890b52809008622785a705ee4bac913923b0bf209ba00dc0750ad210d40da844f0b4e4adc6ca86af1c463cc49408945003a445200cc01922f201d4012801b06ce00642a580ab0042026c0288047041e2d541eb8b1b073603f2028c5a700ea009400d802100a2026c1b380ab0a96006422782cf008e083c060839f0111014689883790699011e1b385a703be43b4887882712620da41ba834d2466053c0f68d02804301d4012801b06ce02ac2a58019004201a4028820f089e012405d92f303e606d44e7909f015a011a028c075041e01242278061139e427c028846500ba030c2e3912f052a01b48a040c3809201d42d385cf060610e48a0405d8b9a179c061405180ea4bcc227804903e606d402e85e700a2030e03a92f3089e01240f985a7069a02c404483e701ca0dfc95e838280d3113c01280210036006402483f300ea113c979804903e606d42d389cf092e01743e985e30d620cbc9198690804301d400d801925e627fc227806904220082023c5cd008e179c1538f52818301d4979844f009207cc9978211041e06d42d389cf213e0654250805d0bce02240368439283a0d34214912e817701d400c802500364bcc4ff8367036a113c2d38827019e077c0ee86170d8619bc01082f500ba0d341bf80e50f5102b636186b123dd011e2e685e301c5006e00c917900ea06d400c85690036031c012941f089e169c2a58047080602b410781d50422074447683d705d20e6c1d08b510b860e142b4844f009207cc2d3909f092e4a043488a1f15d2036406f8e18815b113c0238069073e359c1ce839b004a0f0403a801b283e02ac2b4854b036a0064063855b00924ebc033808920e644c48978153098e02b2055c0f1020202aa056c0ad181e304c1108c04815b025c05680bb017f04bc74f40ad815a02ee76b84711f0d02b621e812f08b61f7c3fd8e8b03823a8204bc94d1ed501a603a80192752012e227804903e60b444fc404780ea009400d941f0a9600640248047041e07540e89289009601a4098806f003a01b405892ad10ea223c38780f080d31ac4197837e809701d46ca82090422113c010404780ea009400d81b5003215a406380752752113c02481f3275e0b4484f806700d2125c08381292502109435886ed065e41cc186837e804301240f98098803701d400c8025003601244e085c90836113c0f985a705a2026484f849725021bb41c9401b803201d417082e30092270420f844f03e6061a00cc075004a06d42d38047012e006401085d31b2a1b0c358801b0176127c26b8d4f20da087483f401b8b4e01d42e986b10d8636540da844f05ce0b0431691eb0035008603a8025012e10e4154801906ce027c02381b5089e169c010804b00ba171c05a84991a9e08740ef90ed14c20b240f9862d023a0cc41b780f480bb169c91385cd00a31b0c218404b889e127c6a7821d01dd008603a80250032011c16091eb0cd5006e24f83f28033025c0238075004a) (ReplayFast.packedGroup 6 0x14c00b844d07e207d40b7832d024e026207ed12d09e103d62a184cf129217ac80980f481f7133490540f58a864992079c15f08e9001e93d87df0ea6001a078c5a5036d03be93d87dd0eba097c47c915e80d70cdc346806a81db00bc945822881d3296406a4061858e05e4079838e804705e416393371c62077c011806101d5034e06993ac81cf0e6c1cf91d081c7136ca1140e18d3a1c4206fd19f2551008629d802081bb504477d40db8c0e005430240d98ab61f4203cc2471b9201e2066c247005a058482640218042116a061c3f3251e0d0a056c3df088a4c92000c25b08961694118821510fa1d7c000409f82e202b2047c23d028d00f601e8f4880b3012484f403d880e3d12003c5a3000e40aa015c02b1e8a00ac2038f488057027c7b6802b013e030c2068de4805703340158437236e030c690843d013e00f404b8e9d011e11d201ec0cd190200ae01580c31a42027c066803d00b1018e9758dac807b363c21e8e411ee236340de937500c6092c7678f6f011200b42d087590ea226dc3ce8805007a3a74a0b8577091d022612591a280b300ac0618d21013e0334738808900b210f47aa84750da613344c5841480b3010c6c7843d00b239046c881bd24b212741c88f6f013a035e997804a8113027c738808880570334015933b013e390479a912b0eb232b498f40599eaa2a3c4c2402b81b20334061809f00b205fc01581a5012e035c4eb8273182100ae7b884d50055035e06b8f7080b3027c02c80db034a025c60440d79b1e10dc06b81bc81b7036464080cc81b3027c044824504963952061cf67013f101c04f408f899a023a04fcf81135a3a7c04f9433019a030c5ca881d1eb245d408b40c381863482069d16b15164c22061c449044a391204fc0cd1a423e1404f89ad1d3d02fe2b29329230d02b6851916b266606aa04fc09f135a02b4061409f813e26b45b880d30092450405f80d902ee3d641248b1281b3012426a84c101b24c54a238aaa81b32b5c97b8e44817f069405f8ae681a70294981409f935a0f642af809f015a034c59640d780921524190844f03e606a2069c175034a02fc60340cf81b6203c0059340819b03347b68407019d0006000903a819f3e04066c0cf1ed20334690927b0fbe132421e823313164322067c407019b3d9c7be89ad1a423a7c22484c92181023e86582570ebe023a04fcb71013d03163ac879d0189032612480ec800f001c1ab40c78bc21672062c231253d030e64080bf034a3022056c249172a3d62052c44904490286220822480c71afc15683c90786018a04fc55f26c5026e2a49240811302c4589407184b208c410a89fc803f007c690406980f6436c3a8401f81121bec00a8f830dae01a400f8f4900e20eec04d4071886a365c6ca80150186391411880a0803f02247b38069086a00547c186d7003e459c6f382051d3e00ec00a8f830b4a46ba00fc6fb002a3e0c36b8069003e39147ac8435002a01c200fc43507ba00546cb8d950d8e292c97480c3003e02842cf85ab1c8a08dc7698f39250208e40bb847515ea3a7c053935680d31bec2a580ab002a01a47c140898a7606f406280ad018a1b5c0de809f011214ec6c786fb002a031c064854b014a03341d98e9b04b610246f1927900431f843ee88050fae0082066c27b07aa346487d92cd19064c1c6768ccb04b63a4a064c4390df60322063c27b0df6005474e8d9104b6333c2a580c307aa261c68c92cd1995031604f808904f614ec6c786fb002a3dbc6cf80c5019a030c1ea8f610766031c59a40cd802a152c5a380c781460332062c0151b3e09ec21e853b1b1e1bec06280c307aa3d841d98ea504f609cc12b8cca818b005413d86fb0a963e2c26480c507aa076c7b040c5887232a489881c31db5027e0448015087a14ec0de80c5018e027c0568e4c818b09ec21e853b0df602c4062845b0fbe1d4c4e98e4d1c3a1b5c12d8b5f259a2c72062ce411d3a3dbc118825b211249e2056c0ad24f1022620380891e89030e525817f23661b62052c17f2261022600a80c31ede022413280a5087a14ec0678e6a8113005406180c51ede39048b384350a763a746f28089240211d2062c0c30df600542a580c48193084c6a040c58a761bec06280691ea239348b380cc818b14ec37d80691edd030e00a80c30192034c0628f5081a7005405380c50199033e22d80ad88a2013c36b843d0a7602b2066c4091bd903260618015018f3dbc062c6d7087a14ec0de804f08a2116c056c7dd015a49f43eb82550aee423c28c83f88187101c06180c10dae10d437d80c5002a01c47aa40c59496167c21e853b1d3a097c9609010818714ec37d80150a960304034c6d71a824d4444f80690ff9030600a84071edd02ee12389b0813709ec12c809b259a346454f827b04b24d6466a40af842a206a056c451009e14ec22386d70fc21f7493e88050fae15dc80883f908260722050c213198101c61098070813f00c43f5409b99aa4d4466540958b4a097c16e81cc8127169412f911b1042177a044d0a1100e484a03ac031216501c611d8cc080d713cc2ba8071049d01a637b86f105c2184c3fb405984f6016202ec5490609007e9ff801e80a3134c1c44047886a2992012c43505b1008622383f6803f05f423f401d802a509a00dc071053500662258f32802b124400c91790029)))) (q (q (ReplayFast.packedGroup 6 0x9e1fe8484800f0f64003821915f1004e08885230026009c5e4855f27da025c12888170362019a013c013015e0fac0a483d9004e0454026810d013a15840198029030e04a2014c2d100da01641908049015206e4052804a804f148c1ec806500b20c848bc855f008e009c084806303fe00dc0c1402785a2012401a80290abe009c08f818700f900a61ec855f007e06e40818028808f157c02340658a46157c04482d1064206e41f58149027e012e01f8059093a113c4e782d1064245e402481f30152041401491d500ca041c25881730096052c05586cf023a34ea044c191011102968ba834281130b4419081b90abe00fc02c8049068645d409f40678b6e204c3c387cb039603448c3401380260304033812b022e042c050931d0111019e0338115025245e405240678a4601cc04380b10092019c0fe803d018a202a009c0c1019e05040858013018e028408b812b0b4608cc2af90c2802704ac5ca814b086e01b404380b322ea03dc07a80130231009e2918bc90b460f742af8fd70f9e1f1c29885bd004d033e088852322f2157c01e80cf1a41011e023811b019f112406740c181822f240888523005a157c2d1823f203903060c481950256045c08585a3033e046424c855f1fae1f3c2988181018246b4185818d21b203da0cfc3dd0b7a06663e390d2832b12340c8c0a9027d06260c48191018e02a45dc4191815e043c09f4189831212340634189891a4ce40a0418783fe060a0abca07149d047634c869d0239023e224808e80270ca4266823d089202e40ab88fd082a1de40098a86830709140d893eb0f2245f20c0c6970b6902960528f6a81cf02f4073816d1fa505fe3cd828482fb136c8b1801d03e20a7c96a815081f304b46ca844b0a4603e408883dd261e025c0be84750996023c8c4814b0ab6008a0bec17d2776052a0bed3472376203c263878d061d05ee059933682ef0114065417581662074063416f811e11d202ac20700a9034e0b780d28127112c04941718a0e007a0b5c44326610586225816082d340942424167825e34820b0c25f207224ba04fc4d5013d0086010852a800f001c100415f800e0eea0aec0071e55056e00384048293001c0a44159800e4bda0a6c00725dd052e0038f58828f001c73d4145800e39e20a1c0071f0505060038dc2827f001c722413d800e38d209bc0071b7504c60038db8825b001c6cb412b800e384a094c0071f71047e0038fc2823b001c7fb411b800e39da08cc0071c21045e0038e02822b001c7f14113800e3f62088c0071ecd04360038ef28217001c6eb4109800e3ba2080c0071fc903fe0038f8481f7001c79640f7800e377a078c0071fe503be0038ef681cb001c7d440d7800e39ca064c0071f7d031e0038e0e8183001c70a40af800e379a050c0071bf502760038fa28137001c6f94097800e3ce203ec0071f55018e0038ee080b7001c6d3404d800e39b2023c0071cbd00be0038e9e80432e1c2944007880e001c0238021005e02bc0de402f880e00ba010c4070042016a023c407005e090c0de8a531c8100be0108e9c800f001c00a8f6e8043001c0608407048606f4024802f00e6011c2208087000e363c6c8825f22f23dac8a08021024a3dc47678063101a01347b44063805e00047a2404d81fe49fa017c407005e090c0de917908820132017c087005e01f4058840700c502562ad938280fb001c83280f680c7001c898843900da06f404380151e8a3da412d8b9502f605d47aa8ecf08ea48947b5844d067209cc66b833b01f5011e20380470882001c00a8f6f01e23cd2023c10b005e03dc023840700c5011e2038007172a021c00a8f6f1e6a3dac7a28f550202438404a894d1ee213540ba804680c7110400380151ede3da4026c0ef1ed500be003824322ce03da010c0210485001e2038f6d080e025c03e802f1d3a06f40508243018e01f40de91791ed610f404b802f1d3a010c22883f3093a122c1a780631b1e092c03980d704da039404e8007031a11d47b484cd106201347678f7101363d543698cd712de1052063c07d012e090c79a912b0eb21d143c4879d0a6206f40178e9d008611441fa8577049632b42dd89c503fe03240638288814302bc7b7407d848605740178e9c80b7090c7a280a71d3900be04b80a1080e3d14203802e809717ec83385810e8100be121802f041e06f40248d95012e11040438073021601f47b7844f03e63dac02593af047e450416882f11d9e00b48d1805b0eb21d4c7b885310fbe17ec833810880fb025c2eb807c805f101c7a28407012e042c08683d91e6a00bc7b58cad00b6154c7b88f6f0bf632d203ec07d1edd043604b807316a5025e203810b012e39040de8f6b021a090c5298f691bba3a72086c243037a294c5ca81111d3a3d541248257019e04342cc8798812f042c72080971e8a090c054848d0379025e04b8f4504860f647b581bd1ed214dc65680a9168a10448ea40979e8a090c1ec80a7015245d40d28097195a2b92088c43d08823aba087c0a9267104363ae878d26da490a085c24322f206f2084c45b20e214d43498350820b1274105804a8057180401540cf84ae033c81740f388ea03cc09b40fb845e31d2057c0af087e03ea081ce891902041a080cf5504823cd207fc5371ed503eea0a9416819b08bc2d280fa81330ecc06640538cd6) (ReplayFast.packedGroup 6 0x1242d08013001a11d4265844b07ba1eb40cc401380262f22005c0131792016412f800d02ce0574225847521c61ddc3bd87610016024401d80ae8017002c02c91670a46015c088400d822200340a58013179205940058059089600d4237801b1a4213240128523005601dc07f85fd21b6012a015d0db0ff1009626483dd0b42014a00dc03700b10036005805902e60444057803b001a00dc690400d80b2169412f844b0019004e00d814b02f2002c042841b266e02a400980590896021c29180af0b4200ec012825f011a1d7c01f803701a50096005801b02964cdc05480af00760164009852302c2025a00dc01b02a6002c8cc80248037004c02c844b0a461a740b7816d017a148c19f823d010a011c5d04013801616c465491672262052c3068153015e00ec02c844b08ea012419481670325002e00d8523002618340054013803601240098d208037006c0a58059007a16c4005808701f205ea00dc5b1007a002c02c80f900a9004e01e80590896132400d875f002600ac8bf80fa8057001c009850700b200f400d87611006112c0c780390055004e02c803d0026006e0979180802700f402c800b1952052c3af878f02690036009808c801700f400684390b6201140a580590896096c8988153009234840888bc909920f742d2822f217e0714005875f107d0036022814b007a006c4078815208a015429187d90eba016412d85a10d3a3ff45e48165001a34848bc8168801b1d74225800c80ab016400d880f0eba42f4057401b800e006a006c4c9123a13bc006850d0121014e8b2920e808b011402c803d04b6014c5e48475009240846904053808a079c291404580b200f42d88007010e09cc30080b6806f00dc3af825f0896011484a80ae808b00dc3af917922e6121201bc25f0092168401b878f0f9201145e490d30221011686a84db010e46c48a980bd02da06740cb82b1064e08ac11381af047a032c03f814b00a6049c02293bb250e0154059404580b60274072804507fe026a024c52300920164031917900ca01f4242406582520ff40644063810e514401b4049806e01068b38024807f044423a83dd234900de09f80018002009603080ae8003001c0a18067006e00941078001275e2f2201bc485008200fc01b844b00022f2423a812504be4c240a5814d047643fc046403f804a083c01f93af0092132c2429117237d012663e8037807e019c9ba8064804b00dc012811100e6021c05884c1000e0ff407280f128820322012c073010e00940248a55006f044400080371d9500960128111000e0004031910d01b9018e00083fd1dcd009608880632822443401240638102001c7a880631e850206092811100e6021c98482c71ad602c4040846d21ae07ba040c073016201cc8a090d723d603ac0a980d8806f5044003803680fb412c3b1880502d500fe0008bc880731324161403780023b6a012c0071ef10066012912280131354305400180b200040038143007a019400c803900120104242806702220f7403080af22f234842d28af508ea01cc043820f22824e3c291807d18fa058c01b401980ca04441ee8061015e112c039808707da121402491791a42097c2d28af508ea006404b9141271e02342918765007e31f403ec621096a0e0200cc25f07ba112c11b858503620064287809280cf03b404b40658296018ea03811080c3102c0884059800e050a02bc3dd03c1012e3e387f901fa0fa201bd2030eaa1d9c016846f1476025406a4029a576025a011c4cb00f61d6c0f4401da04e025a00dc143268e148a001c14308ea096474c80031aad004e3b2803e800f044497c8111000e005429140078026001c248801b0982021c03980b0803716c424882d10642012400993af22f2001c10783d90abe020404381a502ce08fc60340078222005401b804b027e102c2918007007a4c3c04b4007815e001c009808722f2006c291814b22f21f0c1ee847518fa121401e84cb0d3a1114388401b88a6018435a802321fa106c20e88c1003a0ef42f48400800f004c043801b07b200a4a19812b0abe001a014c4db017a05b40a7919b0f86049489280eb0052039c36892b100b2148c2af805680b3151c373873c80af052c0af811d1a2500a68d8819d017a05b42299209010a10740be89c902ed006e26d8013017a05b40a78327010e466c00d80a102ea05ec0a5812b0d3a00a200dc453003610748d88197033a136c05e816d029e1f0c0368125037e4eec091912501ce1b4402b80db0a8e1b9c52e830a80af489c99782fb008a0a74041904303f5012e205813f006e012c29180af00261f0c8bc80a9266e052c23a8c7d015a1212025c13f00262c0c0574037881600da023c41b226900fe1ee90b8806f005401b813f007e02bc291804702ce0f7401e8d2108ea112426685a30466095c86590bf0ebe28ca023c523002606fc236812507ba00f46908c7d0892132402380e10295011e98480bf012d00fe057801301522bec99b814b1a42148c23a808f18f900de0438013090600dc01f8e89010e050408d8145027a012c02380d680974ebc3d484c0807f004c74480870026120c01b81a502ce050401f8b7115cd011e1ee808a807f004c3b780d7275e083ca1483d9183100de744809f0281004e00a8013022100ce02b8bda8053168c1198157210d004e20581110026)) (q (ReplayFast.packedGroup 5 0x2601480090001013e015936f00010136015815e8097455400040498a3e0002023c001005626b2022c02b14e60002021c029110901065138000807f00ac05a403d8056036a01dc029049d00e6015803c806f00ac1ea403388a20002018c04f000100be2b18096805b49bc000402b8002044405392f8805301bc0004025993231ec1ce892726b1008e1188068803b08c412c821502fd005e01680ba80231154000400d801a010401e400d80160004088800d002a050c23a837106521e4c3bb801718fa03cc008818d081610ec4f980ae802f3a24007cbc9001a11d400a81430016000421c8205001e08bc01e400f8b4a002c19480b900024194051800d067e44c40c281530872081401e825906e204cc3c9818d0eee04e42668d2105fa2f6a006c00f008200042ac800d015e1264019400f800232042ac80af002a050c020800b001e31f408883dd007a34848af8259045e1e62007c2030079002e000806d029632a42ac81e7002a002c5ed400988aa0ce2002c06f0601000e000802f0002029c01e8143000a03fc12c85a5000a00dc0018001014e0444a078435042a01c440d815f20221b1c5118d20800b000401580030012000401580030a9200dc21a91ab0c160d940288153000a00740a140058006134421680370462000413b8005029604440a184751a420f7412c8447019900169d992810cce0be417986630262069c6014003804a000c0d88005045a003c02680df028d003e0018c7d000a06c4007902720660402007c235029a006c98b814a800b0004053803c80070004053803d18fa0094001814b0286008c01b8005022200c4007875121b63482007c23100f600a400d4005806e08c4000917913de006c0ad82150eb21d5440d87950ece00140b58112800b08c481a81af001e00148bc801702d6039200bc231002e11bc07487b0806f009409f4023804a04fc0a18c7d046208d401181111a4200c40344023846a08c48bc811108ea12140188022802f05ac0774003828631f400b80031a42111c0088474800708bc63e91790006035c090813c802f0cfc63e8001014e010c01b8d2108aa066c18f80e307464c8c83d806b152e07c400b80cb031646744744037822204fc1ee8074805f0054015d40f0221009600094450221006e0b18bc8802f106c20b896511e1004e09f815517910006000802e801b136c0cd8455002a01bc8aa85330a8e45b487b8151016a005c21c8f0706721bca005c04f08a2030a003c42d0b5216ac2df93888003000409f800b18fa01845ca814b1902001c057810f028600f423a837102761e54690876322f22104242400b800204fc08880590016) (q (ReplayFast.packedGroup 4 0x152401e4001825a001c006813f003a00c40008d21002a050c26a847502220f742d282aa800f10d40028d95000e00ec0198490800300146ca84350002133c2a1802b000d001600980ff002a050c01c8011067e002c09f823104b2004c00a80110d8e10d400f800518f600241d89439285d004e008833f0016152431080130d8e1e2c21a92ed0ba217348a685ab0b52156c2368111128a1f4402f40118032004400a80030072003c0a5813f003a34840a1802f002e096423a8079006e0ec48d585450e8612a402540198032141c00f854901fd0066001800f027e05c4001800f002200642ad80ff004a00e40a5824708da044401791a6803305c421a85cb25c216ac2d4847b09023654316805d026d004635d80ff004205c400a86bb086a36540968d210002133c00884950031008635786bb002a150c3788020806f00e407f813f003a050c12c8098804300dc0268d2102864c3407f4007883a001a008c011004100c602880388027000c009402f80060562015c01113c500765e48003805200ac09f803907da12140018015005e4ebc0fe801d028500be0188033002a00ac01f80410092013c02290cd269a010a001c111081604440578003046200bc36e4051846204fa015c00d0053011c088402588f21aec541400580560092000c0050001) (ReplayFast.packedGroup 1 0x390222000400e8c7d0006011c01a8015000a050c00d800700463482003c02d004d0016001800f027d000601480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34417 : (runProg 6 (evenMask 217) (s34417,get4 s34417 0) p34417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h66 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1005 52),(R Z4500 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5208 u86 86),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6839 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4022 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1206,Z4672,Z1206,Z1206⟩,⟨(R u108 Z2155 108),(R Z5431 u86 86),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3136 121),Z7024,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4190,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R Z4797 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R Z5698 u56 56),Z2379,Z2379⟩,⟨Z3268,(R Z7271 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z718 u80 80),(R Z4346 u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1549,Z5079,Z1549,Z1549⟩,⟨(R Z2642 u116 116),(R (R Z6236 u16 16) u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3463,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1044 21),Z4536,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1894 101),Z5310,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2938 121),(R (R Z6902 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z352,Z4070,Z352,Z352⟩,⟨(R Z1249 u86 86),Z4704,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2211,(R Z5474 u86 86),Z2211,Z2211⟩,⟨Z3181,(R (R Z7076 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨(R u108 Z600 108),Z4234,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),(R Z4825 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3298,Z7314,Z3298,Z3298⟩⟩,⟨⟨Z770,Z4378,Z770,Z770⟩,⟨(R u91 Z1586 91),(R Z5100 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2703 37),(R (R Z6348 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3564,(R Z7522 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1106,Z4604,Z1106,Z1106⟩,⟨(R u37 Z1962 37),(R Z5359 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2956 57),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,(R Z4751 u8 8),Z1344,Z1344⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z5505 u56 56) u86 86),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3201,Z7179,Z3201,Z3201⟩⟩,⟨⟨Z654,Z4270,Z654,Z654⟩,⟨Z1501,(R Z4876 u8 8),Z1501,Z1501⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z5849 u56 56),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3315,(R (R Z7410 u16 16) u80 80),Z3315,Z3315⟩⟩,⟨⟨Z897,Z4422,Z897,Z897⟩,⟨Z1634,Z5141,Z1634,Z1634⟩,⟨Z2784,(R (R Z6716 u16 16) u80 80),Z2784,Z2784⟩,⟨Z3618,Z7654,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z184,(R Z3986 u8 8),Z184,Z184⟩,⟨Z1180,Z4638,Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z5407,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6976,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,⟨(R u91 Z1379 91),(R Z4776 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z5607,Z2325,Z2325⟩,⟨Z3239,(R Z7207 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z688,Z4306,Z688,Z688⟩,⟨Z1517,(R Z4901 u8 8),Z1517,Z1517⟩,⟨(R u52 Z2554 52),Z5872,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3386,(R (R Z7442 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z936,Z4460,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5179 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2831 u56 56),(R (R Z6779 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3694,(R (R Z7743 u98 98) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z4508,Z1018,Z1018⟩,⟨(R u36 Z1831 36),(R (R Z5218 u56 56) u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2915 57),(R Z6847 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4032 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4680 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),(R Z5441 u86 86),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3143 121),Z7037,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4202,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z4802 u8 8) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z5732,Z2388,Z2388⟩,⟨Z3276,(R (R Z7293 u16 16) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z722,(R (R Z4354 u56 56) u86 86),Z722,Z722⟩,⟨Z1553,(R Z5084 u56 56),Z1553,Z1553⟩,⟨(R u52 Z2649 52),(R (R Z6304 u16 16) u80 80),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3495,(R (R Z7476 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4544,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R Z5322 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R Z6909 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z391,Z4086,Z391,Z391⟩,⟨Z1254,(R Z4712 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2252 108),(R Z5481 u86 86),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3186,(R Z7110 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u108 Z611 108),Z4244,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1455 21),(R Z4838 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2429,(R Z5803 u56 56),Z2429,Z2429⟩,⟨Z3303,(R Z7362 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R Z774 u80 80),Z4394,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),Z5112,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),Z6380,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3572,(R Z7531 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,Z4612,Z1110,Z1110⟩,⟨(R u37 Z1973 37),Z5370,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2976 121),(R (R Z6941 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨Z1351,(R Z4755 u8 8),Z1351,Z1351⟩,⟨(R u37 Z2278 37),(R Z5528 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3205,(R (R Z7188 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z665,Z4282,Z665,Z665⟩,⟨Z1505,(R Z4886 u8 8),Z1505,Z1505⟩,⟨(R u108 Z2473 108),(R Z5853 u56 56),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3333,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z906,Z4434,Z906,Z906⟩,⟨Z1645,Z5159,Z1645,Z1645⟩,⟨Z2796,Z6731,Z2796,Z2796⟩,⟨Z3633,Z7675,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z3994 u8 8),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1184,Z4648,Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z5411,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3052,Z6986,Z3052,Z3052⟩⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,⟨(R u91 Z1383 91),(R Z4781 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z5640,Z2345,Z2345⟩,⟨Z3246,(R Z7230 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z694 u16 16),(R Z4316 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1527,Z5057,Z1527,Z1527⟩,⟨Z2585,(R Z5998 u104 104),Z2585,Z2585⟩,⟨Z3417,(R (R (R Z7447 u16 16) u80 80) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),(R Z5183 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2841,(R (R Z6787 u16 16) u80 80),Z2841,Z2841⟩,⟨Z3710,(R Z7756 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨(R u37 Z1883 37),(R Z5231 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2930 121),(R Z6858 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4040 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1235,Z4688,Z1235,Z1235⟩,⟨(R Z2194 u44 44),(R Z5451 u86 86),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3155,Z7048,Z3155,Z3155⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨(R u91 Z1421 91),(R (R Z4807 u8 8) u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z5737,Z2401,Z2401⟩,⟨(R Z3285 u56 56),(R (R Z7298 u16 16) u80 80),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4360 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1560 27),(R Z5089 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2656 52),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3521,(R Z7502 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),Z4552,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1903 101),(R Z5326 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4098,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4720 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),(R Z5493 u86 86),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3193,(R Z7135 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z628,(R Z4254 u86 86),Z628,Z628⟩,⟨Z1483,(R Z4847 u8 8),Z1483,Z1483⟩,⟨Z2433,(R Z5812 u56 56),Z2433,Z2433⟩,⟨Z3307,(R (R Z7399 u16 16) u80 80),Z3307,Z3307⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4402,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5116,Z1606,Z1606⟩,⟨Z2753,(R Z6552 u98 98),Z2753,Z2753⟩,⟨Z3589,Z7565,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3888,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u101 Z1997 101),Z5388,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),Z6947,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,⟨Z1355,(R Z4760 u8 8),Z1355,Z1355⟩,⟨(R u101 Z2307 101),(R Z5581 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3209,(R (R Z7193 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z670,Z4290,Z670,Z670⟩,⟨Z1509,(R Z4891 u8 8),Z1509,Z1509⟩,⟨(R u121 Z2516 121),(R Z5857 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3372,(R (R Z7432 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z913,Z4444,Z913,Z913⟩,⟨Z1654,(R Z5168 u56 56),Z1654,Z1654⟩,⟨(R Z2803 u86 86),Z6750,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3641,(R Z7695 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4002 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),Z4656,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2138 u44 44),Z5415,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u108 Z3097 108),(R Z6998 u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4174 u56 56),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1388 91),(R Z4785 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z5661,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3258,(R Z7248 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z704,(R Z4324 u86 86),Z704,Z704⟩,⟨Z1533,Z5066,Z1533,Z1533⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6064 u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3437,(R (R (R Z7452 u16 16) u80 80) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u91 Z973 91),Z4480,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1812 u100 100),(R Z5189 u56 56),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R Z6796 u98 98),Z2855,Z2855⟩,⟨Z3718,(R Z7773 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u116 116),Z4528,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1890 101),(R Z5299 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2934 121),Z6873,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z347,(R Z4048 u8 8),Z347,Z347⟩,⟨Z1245,(R Z4696 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2201 108),(R (R Z5460 u56 56) u86 86),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3173,(R (R Z7070 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4222,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z4812 u8 8) u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R Z5749 u56 56),Z2407,Z2407⟩,⟨Z3294,(R (R Z7304 u16 16) u80 80),Z3294,Z3294⟩⟩,⟨⟨Z764,(R Z4368 u86 86),Z764,Z764⟩,⟨(R u27 Z1572 27),(R Z5095 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R (R Z6328 u16 16) u80 80),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,⟨Z3545,(R Z7512 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u21 Z1102 21),Z4596,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1941 101),Z5338,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),Z6931,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4106 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1324,Z4728,Z1324,Z1324⟩,⟨(R u108 Z2268 108),(R Z5498 u86 86),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3197,(R (R Z7173 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z643 u5 5),Z4262,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,(R Z4857 u8 8),Z1496,Z1496⟩,⟨Z2438,Z5840,Z2438,Z2438⟩,⟨Z3311,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3311,Z3311⟩⟩,⟨⟨(R Z878 u85 85),Z4412,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1629 u16 16),Z5132,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6612 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3613,(R (R Z7644 u98 98) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3978 u8 8),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u21 Z1152 21),Z4630,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u36 Z2016 36),Z5403,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6956,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z486,Z4142,Z486,Z486⟩,⟨(R u27 Z1363 27),(R Z4765 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2316 101),Z5596,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3232,(R (R Z7199 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨Z678,(R Z4298 u56 56),Z678,Z678⟩,⟨Z1513,(R Z4895 u8 8),Z1513,Z1513⟩,⟨Z2537,(R Z5864 u56 56),Z2537,Z2537⟩,⟨Z3378,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4452,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1658 u80 80),Z5175,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2824,Z6758,Z2824,Z2824⟩,⟨Z3668,(R (R Z7733 u98 98) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4014 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z4664,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2143 u44 44),(R Z5424 u86 86),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z3110 57),(R Z7013 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4182,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),(R Z4793 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z5690,Z2374,Z2374⟩,⟨Z3263,Z7259,Z3263,Z3263⟩⟩,⟨⟨Z714,(R Z4336 u86 86),Z714,Z714⟩,⟨Z1542,Z5072,Z1542,Z1542⟩,⟨(R u52 Z2600 52),(R (R Z6176 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3447,(R (R Z7459 u16 16) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u91 Z982 91),Z4490,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,(R Z5193 u86 86),Z1817,Z1817⟩,⟨Z2889,Z6820,Z2889,Z2889⟩,⟨Z3742,(R Z7811 u104 104),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),Z4502,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u36 Z1825 36),(R Z5214 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2909 u104 104),(R (R Z6840 u98 98) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4024 u8 8),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1212,Z4674,Z1212,Z1212⟩,⟨(R u108 Z2156 108),(R Z5432 u86 86),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3137 121),Z7026,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4192,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z4798 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,Z5700,Z2380,Z2380⟩,⟨Z3270,Z7278,Z3270,Z3270⟩⟩,⟨⟨(R Z719 u80 80),(R Z4348 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1550 u86 86),Z5081,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2644 u116 116),(R Z6254 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3465,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4538 u56 56),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1895 101),(R Z5315 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2939 121),Z6903,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z380,Z4072,Z380,Z380⟩,⟨(R Z1250 u86 86),Z4706,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2214,(R (R Z5477 u56 56) u86 86),Z2214,Z2214⟩,⟨Z3182,(R (R Z7079 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z605,(R Z4238 u56 56),Z605,Z605⟩,⟨(R u91 Z1430 91),(R Z4826 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,Z5797,Z2420,Z2420⟩,⟨Z3299,(R Z7343 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R Z771 u80 80),Z4380,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z5109,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6362 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3566,(R (R Z7523 u98 98) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R Z4606 u56 56),Z1107,Z1107⟩,⟨(R u37 Z1970 37),Z5360,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2973 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z4752 u8 8),Z1345,Z1345⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5506 u86 86),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3202,(R Z7180 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z656,Z4272,Z656,Z656⟩,⟨Z1502,(R Z4882 u8 8),Z1502,Z1502⟩,⟨(R u108 Z2462 108),Z5850,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3316,(R (R Z7423 u16 16) u80 80),Z3316,Z3316⟩⟩,⟨⟨Z898,Z4424,Z898,Z898⟩,⟨Z1636,Z5145,Z1636,Z1636⟩,⟨Z2790,(R Z6723 u104 104),Z2790,Z2790⟩,⟨Z3619,(R Z7661 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3988 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1181,Z4640,Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R Z5408 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6977,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨(R u91 Z1380 91),(R Z4777 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z5633,Z2329,Z2329⟩,⟨Z3240,Z7209,Z3240,Z3240⟩⟩,⟨⟨Z689,Z4308,Z689,Z689⟩,⟨Z1518,(R Z4902 u8 8),Z1518,Z1518⟩,⟨(R u52 Z2557 52),Z5963,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3388,(R (R Z7443 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u27 Z941 27),Z4462,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5180,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,(R (R Z6782 u16 16) u80 80),Z2837,Z2837⟩,⟨Z3696,(R (R Z7745 u98 98) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,Z4510,Z1021,Z1021⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5219 u86 86),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u57 Z2917 57),(R Z6848 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4034 u8 8) u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z4682,Z1232,Z1232⟩,⟨Z2170,(R Z5443 u86 86),Z2170,Z2170⟩,⟨(R u121 Z3144 121),(R (R Z7038 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4204,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z4804 u8 8) u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z5734 u56 56),Z2389,Z2389⟩,⟨Z3277,(R (R Z7295 u16 16) u80 80),Z3277,Z3277⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4355 u56 56) u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1554 27),Z5085,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R u36 Z2650 36) 52),(R (R Z6308 u16 16) u80 80),(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,⟨Z3512,(R (R Z7477 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4546,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R (R Z5323 u56 56) u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),Z6911,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4714 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R Z5485 u86 86),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3187,Z7122,Z3187,Z3187⟩⟩,⟨⟨(R Z612 u80 80),Z4246,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1470,(R Z4842 u8 8),Z1470,Z1470⟩,⟨Z2430,Z5805,Z2430,Z2430⟩,⟨Z3304,(R Z7372 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z775 u80 80),Z4396,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),Z5113,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),Z6472,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3575,(R Z7540 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z4614,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z5372,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2977 121),(R (R Z6943 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨Z1352,(R Z4756 u8 8),Z1352,Z1352⟩,⟨(R u37 Z2285 37),(R Z5538 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3206,(R (R Z7190 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z666,Z4284,Z666,Z666⟩,⟨Z1506,(R Z4887 u8 8),Z1506,Z1506⟩,⟨(R (R Z2485 u80 80) u104 104),Z5854,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3337,(R (R Z7428 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z908,Z4436,Z908,Z908⟩,⟨Z1647,(R Z5161 u56 56),Z1647,Z1647⟩,⟨Z2800,Z6739,Z2800,Z2800⟩,⟨Z3635,(R Z7688 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),(R Z3996 u8 8),(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,⟨Z1193,Z4650,Z1193,Z1193⟩,⟨Z2112,(R Z5412 u56 56),Z2112,Z2112⟩,⟨(R Z3075 u44 44),(R Z6992 u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z506 u66 66),Z4168,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1384 91),(R Z4782 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z5642,Z2348,Z2348⟩,⟨Z3251,(R Z7238 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R Z695 u16 16),(R Z4318 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1529,(R Z5058 u86 86),Z1529,Z1529⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6000 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3432,(R (R (R Z7448 u16 16) u80 80) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u91 Z967 91),Z4470,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨Z2843,(R (R Z6788 u16 16) u80 80),Z2843,Z2843⟩,⟨Z3713,(R Z7757 u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3813,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z4522,Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z5251,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),(R Z6860 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z331,(R Z4042 u8 8),Z331,Z331⟩,⟨Z1236,Z4690,Z1236,Z1236⟩,⟨(R Z2195 u44 44),(R Z5452 u86 86),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3158,(R (R Z7053 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4212,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z5741,Z2403,Z2403⟩,⟨Z3291,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R Z749 u16 16),(R Z4362 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1565 27),(R Z5090 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R u36 Z2657 36) 52),(R (R Z6316 u16 16) u80 80),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3522,(R Z7504 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1099 21),Z4590,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1904 101),Z5332,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2948 57),(R Z6922 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4100,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4722,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),(R Z5494 u86 86),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3194,Z7139,Z3194,Z3194⟩⟩,⟨⟨(R Z639 u5 5),(R Z4256 u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1489,(R Z4852 u8 8),Z1489,Z1489⟩,⟨Z2434,Z5814,Z2434,Z2434⟩,⟨Z3308,(R (R Z7400 u16 16) u80 80),Z3308,Z3308⟩⟩,⟨⟨(R u65 Z859 65),(R Z4406 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,Z5125,Z1621,Z1621⟩,⟨Z2771,(R Z6564 u98 98),Z2771,Z2771⟩,⟨Z3593,(R Z7633 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3915 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1115,Z4622,Z1115,Z1115⟩,⟨(R u101 Z1998 101),Z5397,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2981 121),Z6948,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z483,Z4136,Z483,Z483⟩,⟨Z1356,(R Z4761 u8 8),Z1356,Z1356⟩,⟨(R u101 Z2310 101),(R Z5582 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3210,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨Z1510,(R Z4892 u8 8),Z1510,Z1510⟩,⟨(R u121 Z2523 121),Z5860,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3373,(R (R Z7433 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z918,Z4446,Z918,Z918⟩,⟨(R Z1655 u80 80),Z5171,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2804 u86 86),(R Z6754 u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3661,(R Z7696 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,(R Z4004 u8 8),Z247,Z247⟩,⟨(R Z1197 u85 85),(R Z4658 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2139 u44 44),Z5417,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z3100 u116 116),(R Z7001 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4176 u56 56),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1389 91),(R Z4787 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,Z5662,Z2367,Z2367⟩,⟨Z3259,(R (R Z7249 u98 98) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z705,(R Z4326 u86 86),Z705,Z705⟩,⟨Z1536,Z5067,Z1536,Z1536⟩,⟨(R Z2592 u98 98),(R Z6070 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3441,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u91 Z977 91),Z4482,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1813 u100 100),Z5190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2856,(R Z6798 u104 104),Z2856,Z2856⟩,⟨Z3719,(R Z7774 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u116 116),Z4530,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1891 101),Z5300,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2935 121),Z6877,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z348,Z4052,Z348,Z348⟩,⟨Z1246,Z4698,Z1246,Z1246⟩,⟨(R u108 Z2203 108),(R Z5461 u86 86),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3174,(R (R Z7071 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4226,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),(R Z4819 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z5750,Z2411,Z2411⟩,⟨Z3295,(R (R Z7305 u16 16) u80 80),Z3295,Z3295⟩⟩,⟨⟨Z765,Z4370,Z765,Z765⟩,⟨(R u91 Z1580 91),(R Z5096 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R (R Z6332 u16 16) u80 80),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3546,Z7513,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1103 21),Z4598,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1958,Z5339,Z1958,Z1958⟩,⟨(R u57 Z2952 57),(R (R Z6932 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z4730,Z1329,Z1329⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5500 u86 86),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3198,Z7174,Z3198,Z3198⟩⟩,⟨⟨(R Z644 u5 5),Z4264,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1498 u85 85),(R Z4858 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,Z5841,Z2443,Z2443⟩,⟨Z3312,(R (R Z7405 u16 16) u80 80),Z3312,Z3312⟩⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨(R Z1630 u16 16),(R Z5134 u56 56),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6628 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3614,(R Z7646 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z172,(R Z3980 u8 8),Z172,Z172⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5404 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6958,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z488,Z4144,Z488,Z488⟩,⟨(R u27 Z1365 27),(R Z4766 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2317 101),Z5602,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3233,(R (R Z7200 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨Z679,(R Z4300 u56 56),Z679,Z679⟩,⟨Z1514,(R (R Z4898 u8 8) u56 56),Z1514,Z1514⟩,⟨Z2541,(R Z5869 u56 56),Z2541,Z2541⟩,⟨Z3380,(R (R Z7438 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z933 u66 66),(R Z4454 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1659,Z5176,Z1659,Z1659⟩,⟨(R Z2827 u56 56),Z6759,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3670,(R Z7736 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4016 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨(R u108 Z2144 108),(R (R Z5427 u56 56) u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3112 57),(R Z7014 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R Z4794 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,Z5693,Z2376,Z2376⟩,⟨Z3264,Z7263,Z3264,Z3264⟩⟩,⟨⟨Z715,(R Z4340 u86 86),Z715,Z715⟩,⟨Z1545,(R Z5073 u86 86),Z1545,Z1545⟩,⟨Z2632,Z6179,Z2632,Z2632⟩,⟨Z3449,(R (R Z7460 u16 16) u80 80),Z3449,Z3449⟩⟩,⟨⟨Z985,Z4492,Z985,Z985⟩,⟨(R u36 Z1819 36),Z5194,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2894,(R Z6821 u104 104),Z2894,Z2894⟩,⟨Z3743,Z7834,Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1010,Z4504,Z1010,Z1010⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5215 u86 86),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6842 u98 98),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z4026 u8 8),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4676,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2159 108),(R Z5436 u86 86),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3138 121),Z7028,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4196 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z4800 u8 8) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R Z5702 u56 56),Z2381,Z2381⟩,⟨Z3271,Z7282,Z3271,Z3271⟩⟩,⟨⟨(R Z720 u80 80),(R Z4350 u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1551 u86 86),Z5082,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2645 u116 116),Z6276,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3488,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4540 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),(R Z5318 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2940 121),Z6906,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z382,Z4078,Z382,Z382⟩,⟨(R Z1251 u86 86),Z4708,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2222,(R Z5478 u86 86),Z2222,Z2222⟩,⟨Z3183,(R (R Z7080 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z606 108),(R Z4240 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1446,(R Z4827 u8 8),Z1446,Z1446⟩,⟨Z2424,(R Z5798 u56 56),Z2424,Z2424⟩,⟨Z3300,Z7347,Z3300,Z3300⟩⟩,⟨⟨(R Z772 u80 80),Z4386,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z5110,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6364 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3569,(R Z7525 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R Z4608 u56 56),Z1108,Z1108⟩,⟨(R u37 Z1971 37),Z5361,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2974 121),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1347,(R (R Z4753 u8 8) u86 86),Z1347,Z1347⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5507 u86 86),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3203,Z7182,Z3203,Z3203⟩⟩,⟨⟨Z657,Z4278,Z657,Z657⟩,⟨Z1503,(R Z4883 u8 8),Z1503,Z1503⟩,⟨Z2464,Z5851,Z2464,Z2464⟩,⟨Z3326,(R (R (R Z7424 u16 16) u80 80) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z901,Z4426,Z901,Z901⟩,⟨Z1641,Z5146,Z1641,Z1641⟩,⟨Z2791,Z6725,Z2791,Z2791⟩,⟨Z3620,(R Z7662 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z3990 u8 8) u86 86),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1182,Z4642,Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z5409,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6979,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,⟨(R u91 Z1381 91),(R Z4778 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R Z5634 u56 56),Z2341,Z2341⟩,⟨Z3241,Z7210,Z3241,Z3241⟩⟩,⟨⟨Z690,Z4310,Z690,Z690⟩,⟨Z1519,(R Z4903 u8 8),Z1519,Z1519⟩,⟨Z2560,(R (R Z5972 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3390,(R (R (R Z7444 u16 16) u80 80) u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u27 Z945 27),Z4464,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5181,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2838,(R (R (R Z6783 u16 16) u80 80) u98 98),Z2838,Z2838⟩,⟨Z3707,(R (R Z7746 u98 98) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,Z4512,Z1026,Z1026⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5221 u86 86),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u57 Z2924 57),Z6850,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4036 u8 8) u56 56),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1233,Z4684,Z1233,Z1233⟩,⟨(R Z2191 u44 44),(R Z5447 u86 86),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z3149 121),Z7042,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4206,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),(R (R Z4805 u8 8) u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z5735,Z2392,Z2392⟩,⟨Z3280,(R (R Z7296 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z724,(R (R Z4356 u56 56) u86 86),Z724,Z724⟩,⟨(R u27 Z1558 27),Z5086,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2651 52),(R (R (R Z6309 u16 16) u80 80) u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3517,(R (R Z7478 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1096 21),Z4548,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),(R Z5324 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z6916,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4090,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4716 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z5487 u86 86),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3188,(R Z7131 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨Z1476,(R Z4843 u8 8),Z1476,Z1476⟩,⟨Z2431,(R Z5807 u56 56),Z2431,Z2431⟩,⟨Z3305,(R Z7374 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z776,Z4398,Z776,Z776⟩,⟨(R u91 Z1598 91),Z5114,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),(R Z6536 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3578,Z7554,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z4616,Z1112,Z1112⟩,⟨(R u101 Z1995 101),Z5383,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2978 121),(R (R Z6944 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z472,(R Z4130 u86 86),Z472,Z472⟩,⟨Z1353,(R Z4757 u8 8),Z1353,Z1353⟩,⟨(R u37 Z2291 37),(R Z5555 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3207,(R (R Z7191 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z668,Z4286,Z668,Z668⟩,⟨Z1507,(R Z4888 u8 8),Z1507,Z1507⟩,⟨Z2488,Z5855,Z2488,Z2488⟩,⟨Z3339,(R (R Z7429 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z909,Z4438,Z909,Z909⟩,⟨Z1650,Z5163,Z1650,Z1650⟩,⟨(R Z2801 u86 86),Z6748,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3637,(R Z7691 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3998 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z4652,Z1194,Z1194⟩,⟨Z2117,(R Z5413 u56 56),Z2117,Z2117⟩,⟨(R u108 Z3090 108),(R (R Z6993 u98 98) u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z507 u66 66),Z4170,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1385 91),(R Z4783 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),(R Z5659 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3252,Z7239,Z3252,Z3252⟩⟩,⟨⟨Z702,(R Z4320 u86 86),Z702,Z702⟩,⟨Z1530,Z5059,Z1530,Z1530⟩,⟨(R Z2589 u116 116),Z6028,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3433,(R (R (R Z7450 u16 16) u80 80) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z970 91),Z4472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u36 Z1773 36),(R Z5187 u56 56),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2850,(R (R Z6791 u16 16) u80 80),Z2850,Z2850⟩,⟨Z3715,(R Z7770 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z4524,Z1036,Z1036⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5282,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2932 121),(R Z6862 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R Z4044 u8 8),Z334,Z334⟩,⟨Z1237,Z4692,Z1237,Z1237⟩,⟨(R u108 Z2197 108),(R Z5453 u86 86),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3160,Z7057,Z3160,Z3160⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4218,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R (R Z4810 u8 8) u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R Z5747 u56 56),Z2404,Z2404⟩,⟨Z3292,(R (R Z7301 u16 16) u80 80),Z3292,Z3292⟩⟩,⟨⟨Z761,(R Z4364 u86 86),Z761,Z761⟩,⟨(R u27 Z1566 27),(R Z5091 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1100 21),Z4592,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1939 101),Z5335,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2949 57),(R Z6924 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4102,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),(R (R Z5495 u56 56) u86 86),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3195,(R Z7146 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z640 u5 5),Z4258,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1494 u85 85),(R (R Z4855 u8 8) u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,Z5815,Z2435,Z2435⟩,⟨Z3309,(R (R (R Z7401 u16 16) u80 80) u98 98),Z3309,Z3309⟩⟩,⟨⟨(R u65 Z866 65),(R Z4408 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1627 u16 16),Z5127,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6570 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3595,Z7640,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,(R Z3974 u8 8),Z139,Z139⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z5400,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2982 121),(R Z6949 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z484,Z4138,Z484,Z484⟩,⟨Z1357,(R Z4762 u8 8),Z1357,Z1357⟩,⟨(R u101 Z2311 101),(R Z5583 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3211,(R (R Z7196 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z676,Z4294,Z676,Z676⟩,⟨Z1511,(R Z4893 u8 8),Z1511,Z1511⟩,⟨(R u121 Z2529 121),Z5861,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,(R (R (R Z7434 u16 16) u80 80) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z924,Z4448,Z924,Z924⟩,⟨(R Z1656 u80 80),Z5172,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2805 u86 86),Z6755,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3663,Z7699,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4006 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R Z4660 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2140 u44 44),(R Z5419 u86 86),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3105,(R Z7010 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨(R u91 Z1390 91),(R Z4790 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z5676 u56 56),Z2368,Z2368⟩,⟨Z3260,(R Z7251 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z706,(R Z4328 u86 86),Z706,Z706⟩,⟨Z1538,(R Z5069 u56 56),Z1538,Z1538⟩,⟨(R (R Z2593 u98 98) u116 116),Z6080,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3443,(R (R Z7455 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z979 91),Z4486,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1814 u100 100),Z5191,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2858,Z6800,Z2858,Z2858⟩,⟨Z3722,(R Z7803 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u116 116),Z4532,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1892 101),(R Z5307 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2936 121),(R (R Z6886 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z349,Z4058,Z349,Z349⟩,⟨Z1247,Z4700,Z1247,Z1247⟩,⟨(R u108 Z2205 108),(R Z5462 u86 86),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3178,(R (R (R Z7072 u16 16) u80 80) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z593,Z4230,Z593,Z593⟩,⟨(R u91 Z1427 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z5751,Z2414,Z2414⟩,⟨Z3296,Z7309,Z3296,Z3296⟩⟩,⟨⟨Z766,Z4372,Z766,Z766⟩,⟨(R u91 Z1584 91),(R (R Z5098 u56 56) u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6340 u16 16) u80 80),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3550,Z7516,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1104 21),Z4600,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1960 37),Z5341,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2953 57),(R (R Z6934 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z4732,Z1330,Z1330⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z5503 u56 56) u86 86),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3199,Z7177,Z3199,Z3199⟩⟩,⟨⟨Z647,Z4266,Z647,Z647⟩,⟨(R Z1499 u85 85),(R Z4869 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2449,(R Z5847 u56 56),Z2449,Z2449⟩,⟨Z3313,(R (R Z7406 u16 16) u80 80),Z3313,Z3313⟩⟩,⟨⟨Z894,Z4416,Z894,Z894⟩,⟨(R Z1631 u16 16),Z5135,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2780,Z6656,Z2780,Z2780⟩,⟨Z3615,(R Z7650 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,(R Z3982 u8 8),Z173,Z173⟩,⟨(R u21 Z1160 21),(R Z4634 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2067 57),Z5405,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6972 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,⟨(R u27 Z1377 27),(R Z4767 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z5605,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3234,Z7204,Z3234,Z3234⟩⟩,⟨⟨Z680,Z4302,Z680,Z680⟩,⟨Z1515,(R (R Z4899 u8 8) u56 56),Z1515,Z1515⟩,⟨Z2548,(R Z5870 u56 56),Z2548,Z2548⟩,⟨Z3382,(R (R Z7439 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R Z4456 u56 56),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5177,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2829 u56 56),(R (R Z6764 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3689,(R Z7739 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z288,(R Z4018 u8 8),Z288,Z288⟩,⟨Z1202,Z4668,Z1202,Z1202⟩,⟨(R u108 Z2147 108),(R Z5429 u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3118 57),(R Z7015 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4186,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,(R (R Z4795 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2377,Z5695,Z2377,Z2377⟩,⟨Z3265,(R Z7266 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z716,(R Z4342 u86 86),Z716,Z716⟩,⟨(R Z1547 u86 86),Z5074,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2639,(R Z6194 u98 98),Z2639,Z2639⟩,⟨Z3456,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z989,Z4494,Z989,Z989⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5202,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2900,Z6823,Z2900,Z2900⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,Z4506,Z1016,Z1016⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5216 u86 86),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6843 u98 98),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z300,(R Z4028 u8 8),Z300,Z300⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4678 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2162,(R Z5440 u86 86),Z2162,Z2162⟩,⟨(R u121 Z3142 121),Z7035,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4200,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z4801 u8 8) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z5703 u56 56),Z2382,Z2382⟩,⟨Z3274,Z7291,Z3274,Z3274⟩⟩,⟨⟨(R Z721 u80 80),(R Z4352 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u86 86),Z5083,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2646,(R (R Z6296 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3491,(R (R Z7474 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4542,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),(R Z5321 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2941 121),(R Z6907 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z385,Z4080,Z385,Z385⟩,⟨(R Z1253 u86 86),(R Z4710 u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2250 108),(R Z5479 u86 86),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3184,(R Z7108 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u108 Z607 108),Z4242,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1447,(R Z4831 u8 8),Z1447,Z1447⟩,⟨Z2427,Z5800,Z2427,Z2427⟩,⟨Z3301,Z7348,Z3301,Z3301⟩⟩,⟨⟨(R Z773 u80 80),Z4390,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5111 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2729 101),(R Z6372 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3570,(R Z7528 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,Z4610,Z1109,Z1109⟩,⟨(R u37 Z1972 37),Z5366,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2975 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨Z1350,(R Z4754 u8 8),Z1350,Z1350⟩,⟨Z2276,(R Z5508 u86 86),Z2276,Z2276⟩,⟨Z3204,Z7187,Z3204,Z3204⟩⟩,⟨⟨Z660,Z4280,Z660,Z660⟩,⟨Z1504,(R (R Z4885 u8 8) u56 56),Z1504,Z1504⟩,⟨(R u108 Z2467 108),Z5852,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3331,(R (R Z7425 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z905,Z4428,Z905,Z905⟩,⟨Z1643,Z5147,Z1643,Z1643⟩,⟨Z2793,Z6726,Z2793,Z2793⟩,⟨Z3632,Z7673,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z3992 u8 8) u86 86),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1183,Z4646,Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z5410,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6982 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z501,Z4164,Z501,Z501⟩,⟨(R u91 Z1382 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z5635,Z2342,Z2342⟩,⟨Z3245,Z7229,Z3245,Z3245⟩⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨Z1520,(R Z5038 u56 56),Z1520,Z1520⟩,⟨Z2574,Z5996,Z2574,Z2574⟩,⟨Z3415,(R (R (R (R Z7445 u16 16) u80 80) u98 98) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u27 Z954 27),Z4466,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u36 Z1726 36),Z5182,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2839,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2839,Z2839⟩,⟨Z3708,(R (R Z7747 u98 98) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,Z4518,Z1027,Z1027⟩,⟨(R u37 Z1882 37),Z5228,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2929 57),(R Z6857 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4038 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1234,Z4686,Z1234,Z1234⟩,⟨(R Z2193 u44 44),(R (R Z5450 u56 56) u86 86),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3150 121),Z7047,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R u27 Z1404 27),(R (R Z4806 u8 8) u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,Z5736,Z2398,Z2398⟩,⟨Z3283,(R (R (R Z7297 u16 16) u80 80) u98 98),Z3283,Z3283⟩⟩,⟨⟨Z739,(R Z4358 u86 86),Z739,Z739⟩,⟨(R u27 Z1559 27),Z5087,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u36 Z2655 36) 52),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3519,(R (R Z7482 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1097 21),Z4550,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1902 101),(R Z5325 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R (R Z6917 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z402 u104 104),Z4094,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4718 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),(R Z5492 u86 86),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3192,(R Z7132 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z621,Z4250,Z621,Z621⟩,⟨Z1477,(R Z4846 u8 8),Z1477,Z1477⟩,⟨Z2432,(R Z5811 u56 56),Z2432,Z2432⟩,⟨Z3306,Z7396,Z3306,Z3306⟩⟩,⟨⟨Z830,Z4400,Z830,Z830⟩,⟨Z1603,Z5115,Z1603,Z1603⟩,⟨(R u101 Z2740 101),(R (R Z6538 u98 98) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3579,Z7556,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,Z4618,Z1113,Z1113⟩,⟨(R u101 Z1996 101),(R Z5386 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2979 121),(R (R Z6945 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z475,(R Z4132 u86 86),Z475,Z475⟩,⟨Z1354,(R Z4759 u8 8),Z1354,Z1354⟩,⟨(R u101 Z2304 101),(R Z5568 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3208,(R (R (R Z7192 u16 16) u80 80) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4288,Z669,Z669⟩,⟨Z1508,(R (R Z4890 u8 8) u56 56),Z1508,Z1508⟩,⟨(R u57 Z2490 57),Z5856,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R (R Z7431 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z911,Z4442,Z911,Z911⟩,⟨(R Z1653 u80 80),Z5165,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2802 u86 86),(R (R Z6749 u16 16) u80 80),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3639,(R Z7694 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4000 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),Z4654,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2135,(R Z5414 u56 56),Z2135,Z2135⟩,⟨(R u108 Z3094 108),(R Z6995 u98 98),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z509 u66 66),Z4172,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1387 91),(R (R Z4784 u8 8) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z5660,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,Z7242,Z3257,Z3257⟩⟩,⟨⟨Z703,(R Z4323 u86 86),Z703,Z703⟩,⟨Z1532,Z5065,Z1532,Z1532⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6044 u16 16) u80 80),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3434,(R (R (R Z7451 u16 16) u80 80) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u91 Z971 91),Z4478,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1811,(R Z5188 u56 56),Z1811,Z1811⟩,⟨Z2853,Z6795,Z2853,Z2853⟩,⟨Z3716,(R Z7771 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u116 116),Z4526,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1889 101),(R Z5294 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2933 121),Z6869,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z335,(R Z4046 u8 8),Z335,Z335⟩,⟨Z1244,(R Z4694 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2198 108),(R Z5457 u86 86),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3172,Z7062,Z3172,Z3172⟩⟩,⟨⟨(R Z589 u44 44),Z4220,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z4811 u8 8) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R Z5748 u56 56),Z2406,Z2406⟩,⟨Z3293,(R (R Z7302 u16 16) u80 80),Z3293,Z3293⟩⟩,⟨⟨Z763,(R Z4366 u86 86),Z763,Z763⟩,⟨(R u27 Z1571 27),(R Z5093 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2662 52),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3525,Z7509,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),Z4594,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1940 101),(R Z5336 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2950 57),Z6926,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R Z5496 u86 86),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3196,Z7160,Z3196,Z3196⟩⟩,⟨⟨(R Z642 u5 5),Z4260,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1495 u85 85),(R Z4856 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,(R Z5819 u56 56),Z2437,Z2437⟩,⟨Z3310,(R (R Z7402 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u65 Z872 65),Z4410,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,Z5131,Z1628,Z1628⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6572 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3596,(R Z7643 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u8 8),Z141,Z141⟩,⟨(R u21 Z1151 21),Z4628,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2000 101),Z5401,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2998,Z6953,Z2998,Z2998⟩⟩,⟨⟨Z485,Z4140,Z485,Z485⟩,⟨Z1358,(R (R Z4764 u8 8) u56 56),Z1358,Z1358⟩,⟨(R u101 Z2313 101),Z5587,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,(R (R Z7197 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z677,Z4296,Z677,Z677⟩,⟨Z1512,(R (R Z4894 u8 8) u56 56),Z1512,Z1512⟩,⟨(R u121 Z2532 121),(R Z5863 u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3376,(R (R Z7435 u16 16) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z4450,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R Z1657 u80 80),(R Z5174 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2806,(R Z6756 u104 104),Z2806,Z2806⟩,⟨Z3666,Z7731,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4008 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1199,Z4662,Z1199,Z1199⟩,⟨(R Z2141 u44 44),(R Z5422 u86 86),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3106 57),(R Z7011 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R Z4792 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z5688,Z2371,Z2371⟩,⟨Z3262,(R Z7257 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z707,(R Z4334 u86 86),Z707,Z707⟩,⟨Z1539,Z5070,Z1539,Z1539⟩,⟨Z2594,Z6084,Z2594,Z2594⟩,⟨Z3446,(R (R Z7456 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1815 u100 100),Z5192,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2887,(R Z6819 u98 98),Z2887,Z2887⟩,⟨Z3724,(R Z7807 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u116 116),Z4534,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1893 101),(R Z5308 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2937 121),Z6901,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z350,(R Z4062 u86 86),Z350,Z350⟩,⟨(R Z1248 u86 86),Z4702,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2207,(R Z5463 u86 86),Z2207,Z2207⟩,⟨Z3180,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u108 Z595 108),Z4232,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1428 91),(R Z4823 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2416,Z5752,Z2416,Z2416⟩,⟨Z3297,(R Z7310 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z768,Z4376,Z768,Z768⟩,⟨(R u91 Z1585 91),(R Z5099 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,(R (R Z6344 u16 16) u80 80),Z2700,Z2700⟩,⟨Z3563,Z7519,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1105 21),Z4602,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1961 37),Z5357,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2955 57),(R (R Z6935 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,(R Z4733 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2272 108),(R (R Z5504 u56 56) u86 86),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3200,(R Z7178 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z648,Z4268,Z648,Z648⟩,⟨Z1500,(R Z4874 u8 8),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5848 u56 56),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3314,(R (R Z7408 u16 16) u80 80),Z3314,Z3314⟩⟩,⟨⟨Z896,Z4418,Z896,Z896⟩,⟨(R Z1632 u16 16),Z5136,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2781,Z6688,Z2781,Z2781⟩,⟨Z3616,(R Z7652 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z175,(R Z3984 u8 8),Z175,Z175⟩,⟨(R u21 Z1164 21),(R Z4636 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z5406,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6974 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,⟨(R u91 Z1378 91),(R Z4768 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z5606,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3237,(R Z7205 u98 98),Z3237,Z3237⟩⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨Z1516,(R (R Z4900 u8 8) u56 56),Z1516,Z1516⟩,⟨(R u52 Z2553 52),(R Z5871 u56 56),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3384,(R (R Z7441 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z935 u66 66) u86 86),Z4458,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5178,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2830 u56 56),(R Z6771 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3690,(R (R Z7742 u98 98) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z4020 u8 8),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1203,Z4670,Z1203,Z1203⟩,⟨Z2150,(R Z5430 u86 86),Z2150,Z2150⟩,⟨(R u121 Z3132 121),Z7022,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R Z4796 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,Z5696,Z2378,Z2378⟩,⟨Z3267,(R Z7267 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z717,(R Z4344 u86 86),Z717,Z717⟩,⟨(R Z1548 u86 86),Z5076,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2641 u116 116),(R Z6196 u98 98),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3460,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u52 Z1002 52),(R Z4498 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u36 Z1822 36),(R Z5204 u56 56),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6829 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34417 ok34417)
