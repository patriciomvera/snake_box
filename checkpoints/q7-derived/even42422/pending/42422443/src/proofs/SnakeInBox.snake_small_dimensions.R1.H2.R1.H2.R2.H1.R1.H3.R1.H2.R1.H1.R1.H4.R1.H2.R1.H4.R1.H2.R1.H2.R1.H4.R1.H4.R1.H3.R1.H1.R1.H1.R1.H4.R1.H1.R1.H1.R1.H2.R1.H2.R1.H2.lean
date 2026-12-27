import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548129792067) (lf 57349) (lf 57349)) (node (lf 8265006124671624741008) (lf 129754385449040) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 1153042459476590662) (lf 56630687899719) (lf 56630687899719)) (lf 140203773485231)) (node (node (lf 1216014783430770703) (lf 8264898035527627112476) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 128654538801314) (lf 1071931485487415304) (lf 128654538801314) (lf 128654538801314)) (lf 1810645) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 1080987067414741036) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855301943827497320592) (lf 792714902975676436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12839366271999406669852) (lf 141304224751809)) (node (node (lf 87971467575444) (lf 999897533499818004) (lf 87971467575444) (lf 87971467575444)) (node (lf 8389140539) (lf 1071944679626948640) (lf 8389140539) (lf 8389140539)) (lf 1053968771944571042) (lf 3547567))) (node (node (node (lf 89070240841860) (lf 756691608480841758) (lf 89070240841860) (lf 89070240841860)) (node (lf 99517145063587) (lf 1062970470351863900) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794253) (lf 1071978764487606352) (lf 1794253) (lf 1794253)) (lf 140753663541424)) (node (node (lf 87970662170760) (lf 8264979100320919928860) (lf 87970662170760) (lf 87970662170760)) (node (lf 130304007577765) (lf 666610815545278478) (lf 130304007577765) (lf 130304007577765)) (lf 16711868629) (lf 8658067549)) (node (node (lf 101715631349897) (lf 1080987068756918336) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702591025317) (lf 120956211920916) (lf 134702591025317) (lf 134702591025317)) (lf 1826911) (lf 3178765)) (node (node (lf 86441664369572614550765582) (lf 98417028759584) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658900736126495326236) (lf 140748226822176) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 13208400238163494748198) (lf 3359063))) (node (node (node (lf 4764803079) (lf 1135006071808557108) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 639585919246123016) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 130857722298476) (lf 5302181903) (lf 5302181903)) (lf 8121131109)) (node (node (lf 15944596496403) (lf 9298275991627431346204) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015240155279) (lf 8707655914397899292686) (lf 105015240155279) (lf 105015240155279)) (lf 1008923978503880856) (lf 2089087)) (node (node (lf 102815008776339) (lf 1144052859924365436) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 84667764621338) (lf 2023615) (lf 2023615)) (lf 9371954918370892693662) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 16577232932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 1153011673150914596) (lf 17114325179) (lf 17114325179)) (lf 16040943843) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 6346382606463792283672) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 84671522357256) (lf 92919941079177) (lf 92919941079177)) (lf 102157552558725185994768402) (lf 9298276040562678857908)) (node (node (lf 5838675991) (lf 1080962877890134056) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681343016) (lf 122055320911886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14832853147) (lf 2105473)) (node (node (lf 6241361947) (lf 1112519958971924488) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 129752707727386) (lf 12953526441) (lf 12953526441)) (lf 123710025212065) (lf 3178801)) (node (node (lf 10625756967207516225564) (lf 2023494) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695665) (lf 1071953475720052784) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091565) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 756688309945958424) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 130853897093200) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1153043558988234822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372026984762366017710)) (node (node (lf 113810124972175) (lf 6641602571436743295004) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417261) (lf 9127460872) (lf 1417261) (lf 1417261)) (lf 1745045) (lf 16980599019)) (node (node (lf 10330428900450345582600) (lf 1135039059036438572) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483379) (lf 990873288056553492) (lf 483379) (lf 483379)) (lf 139103322218715) (lf 9482770506746634698944)) (node (node (lf 120957017759892) (lf 1112518860265586708) (lf 120957017759892) (lf 120957017759892)) (node (lf 8389091373) (lf 10738073632) (lf 8389091373) (lf 8389091373)) (lf 1603345245797105700) (lf 3162443))) (node (node (node (lf 2483101701) (lf 1008898685172187176) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 14899142750) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 17180917840) (lf 1925339) (lf 1925339)) (lf 2056437)) (node (node (lf 1204243) (lf 1080969474154692636) (lf 1204243) (lf 1204243)) (node (lf 34637904994319) (lf 693632413309550606) (lf 34637904994319) (lf 34637904994319)) (lf 16711868617) (lf 141304224768221)) (node (node (lf 6789122479188201341064) (lf 1144046259633373248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098977826827436180) (lf 130851816718356) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332690001951) (lf 3293453)) (node (node (lf 122606352326811) (lf 12013797408) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 96768029491236) (lf 4362592287) (lf 4362592287)) (lf 135255434215590) (lf 3195229))) (node (node (node (lf 10134560903) (lf 1135012668878323776) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 5682263782215928414216) (lf 15503532199) (lf 15503532199)) (lf 16040845519) (lf 7852564565)) (node (node (lf 83418980732527781374738436) (lf 8264898036627138740254) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 9530032142) (lf 16040452263) (lf 16040452263)) (lf 1117015867118911640) (lf 115457138711704186634616894)) (node (node (lf 981886983952629915) (lf 74772159815688) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1062934181703106586) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010329693) (lf 3244315)) (node (node (lf 1318945) (lf 12013928496) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 129753378816036) (lf 1581121) (lf 1581121)) (lf 2056427) (lf 3424615))) (node (node (node (lf 7379454313395251101828) (lf 6198817661073102192664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 6493992579054663139336) (lf 101716705222793) (lf 101716705222793)) (lf 981902380739747986) (lf 974935)) (node (node (lf 10671562903) (lf 8265096200508301541416) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 5903651739295679725588) (lf 97318524526761) (lf 97318524526761)) (lf 14698569883) (lf 70927023808609)) (node (node (lf 51129505521685) (lf 98415820800014) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 90170691190816) (lf 16711622825) (lf 16711622825)) (lf 17248821469) (lf 3473717)) (node (node (lf 123705863954585) (lf 120958292295760) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119024) (lf 130853695766576) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9298240007368016167116) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 774704907478728732) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 140749501890640) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 1071986461069115462) (lf 44535120453641) (lf 44535120453641)) (lf 9372022478413690945710)) (node (node (lf 927828394321764486) (lf 1080958479038251036) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7315267629) (lf 120955406614536) (lf 7315267629) (lf 7315267629)) (lf 1761367) (lf 17114816731)) (node (node (lf 10805780631) (lf 1080969475765305396) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 1071938082557181972) (lf 1532083) (lf 1532083)) (lf 139103322218709) (lf 3195139)) (node (node (lf 18144022421519) (lf 98416626106394) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140533) (lf 8191345248612301635616) (lf 8389140533) (lf 8389140533)) (lf 16443613413) (lf 3178833))) (node (node (node (lf 10000343173) (lf 1008900884195442732) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 15972810803) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906611405) (lf 122060555403356) (lf 15906611405) (lf 15906611405)) (lf 2056439)) (node (node (lf 82814444134824463330082835) (lf 1080987066340999196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11142328850567662002214) (lf 87970459942926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16711852233) (lf 141304224653533)) (node (node (lf 10404224882845128286226) (lf 1144046261109768278) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 8117288053041151606810) (lf 1564857) (lf 1564857)) (lf 105784551419033653416149022) (lf 3244303)) (node (node (lf 122606352326799) (lf 792723702357032996) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 11006427172) (lf 4228243487) (lf 4228243487)) (lf 7315742819) (lf 3211615))) (node (node (node (lf 747680011046158471) (lf 1135023663994601556) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 8486285992611741450374) (lf 666607517010395144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1513262256791076936) (lf 16712114389)) (node (node (lf 117110136348821) (lf 8264916051025648255006) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 990869989521752078) (lf 131403384938639) (lf 131403384938639)) (lf 8255152219) (lf 141304358756543)) (node (node (lf 18143888236565) (lf 990890333439754248) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 999883785980477466) (lf 4362543145) (lf 4362543145)) (lf 70925010329633) (lf 3178785)) (node (node (lf 35736342749209) (lf 12013142086) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575985) (lf 990888681219342384) (lf 8657575985) (lf 8657575985)) (lf 1639370194860933164) (lf 3195245))) (node (node (node (lf 17985404932) (lf 8265006119719660945432) (lf 17985404932) (lf 17985404932)) (node (lf 828755251310133384) (lf 8117360100739585015816) (lf 828755251310133384) (lf 828755251310133384)) (lf 1531287651155091538) (lf 2023639)) (node (node (lf 10671546503) (lf 9150593959243499175976) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849681) (lf 6493974571253223391252) (lf 132503030849681) (lf 132503030849681)) (lf 68725987057755) (lf 70926889590849)) (node (node (lf 237589) (lf 806234503185203220) (lf 237589) (lf 237589)) (node (lf 11585104751532957909018) (lf 96767761055776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1153045214564941984) (lf 3473719)) (node (node (lf 123705863938193) (lf 122057803939920) (lf 123705863938193) (lf 123705863938193)) (node (lf 581699) (lf 655430) (lf 581699) (lf 581699)) (lf 9298226494919463764140) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1008892088102420508) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 14764703795) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 745539) (lf 1071977664975962192) (lf 745539) (lf 745539)) (lf 141303419347121)) (node (node (lf 88520417992841) (lf 7084360458003596869660) (lf 88520417992841) (lf 88520417992841)) (node (lf 892973) (lf 130851011411976) (lf 892973) (lf 892973)) (lf 14967038163) (lf 9372081034554964132026)) (node (node (lf 10805780629) (lf 1080969476167958586) (lf 10805780629) (lf 10805780629)) (node (lf 3825639445) (lf 9932767252) (lf 3825639445) (lf 3825639445)) (lf 9298167940976811344028) (lf 3178761)) (node (node (lf 17044242358287) (lf 1062947928685772826) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389042221) (lf 122056528871456) (lf 8389042221) (lf 8389042221)) (lf 1099008066820260004) (lf 3342673))) (node (node (node (lf 1220741) (lf 1144008873016803372) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 17181892736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 140752253354076) (lf 7449747535) (lf 7449747535)) (lf 2056371)) (node (node (lf 10403111059) (lf 1080990364875931676) (lf 10403111059) (lf 10403111059)) (node (lf 11879702671) (lf 792711604440793102) (lf 11879702671) (lf 11879702671)) (lf 15101141145) (lf 1153060609606975708)) (node (node (lf 10404369013426501148690) (lf 1135039062526099552) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466535) (lf 90170288537626) (lf 1466535) (lf 1466535)) (lf 9371954918371161194702) (lf 3391763)) (node (node (lf 122606218043535) (lf 990890335318802468) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 999889283538616356) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 3440993))) (node (node (node (lf 9740061028098481635332) (lf 136355549151352) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 6493947543058389352456) (lf 26940786647049) (lf 26940786647049)) (lf 184724396580936) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 8486276985408123666472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 1071934784022380558) (lf 26941189365801) (lf 26941189365801)) (lf 104576584825608357357961242) (lf 9445881521099734106302)) (node (node (lf 1946378261) (lf 9127780360) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 1153006175592775706) (lf 12953526453) (lf 12953526453)) (lf 70925010214945) (lf 3227941)) (node (node (lf 53330676293661) (lf 120958292295750) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 990888681219424304) (lf 106115691323553) (lf 106115691323553)) (lf 132507057873125) (lf 3211631))) (node (node (node (lf 1171471) (lf 6198817663272125448220) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 990866690986786824) (lf 12550791341) (lf 12550791341)) (lf 14295916693) (lf 17249018101)) (node (node (lf 1253401) (lf 1144046258022760488) (lf 1253401) (lf 1253401)) (node (lf 106114751733905) (lf 87970862596116) (lf 106114751733905) (lf 106114751733905)) (lf 53332555767837) (lf 141304359002305)) (node (node (lf 88521223397525) (lf 98416223453204) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845856923) (lf 990879885126320160) (lf 16845856923) (lf 16845856923)) (lf 15504023779) (lf 3277117)) (node (node (lf 7084274890716363292816) (lf 1466448) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 116561924391044) (lf 999920069864292422) (lf 116561924391044) (lf 116561924391044)) (lf 13503516619794991923246) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 864776894858919964) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 129750358917200) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56629748359175) (lf 14898937926) (lf 56629748359175) (lf 56629748359175)) (lf 140203773452463)) (node (node (lf 87420906365063) (lf 1080956280014962716) (lf 87420906365063) (lf 87420906365063)) (node (lf 128655344124076) (lf 1152996279988043784) (lf 128655344124076) (lf 128655344124076)) (lf 16443482325) (lf 8523833403)) (node (node (lf 10330428900450345598996) (lf 9298167914032467279916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497287824) (lf 792714903646765076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12839492374438441861148) (lf 141304224686273)) (node (node (lf 990879889489084564) (lf 12013699092) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3959857197) (lf 1153009474127577120) (lf 3959857197) (lf 3959857197)) (lf 1876069) (lf 3162439))) (node (node (node (lf 1089541) (lf 131951999713310) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 1112518865097424988) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925325) (lf 1153043558988234832) (lf 1925325) (lf 1925325)) (lf 140753663525040)) (node (node (lf 96766755192968) (lf 1080966175619760156) (lf 96766755192968) (lf 96766755192968)) (node (lf 129754184655012) (lf 81373390077966) (lf 129754184655012) (lf 129754184655012)) (lf 14430150809) (lf 68727329366109)) (node (node (lf 10805780617) (lf 9298167925027583557696) (lf 10805780617) (lf 10805780617)) (node (lf 828761849185206420) (lf 8707854076080038838292) (lf 828761849185206420) (lf 828761849185206420)) (lf 53332690034775) (lf 3195149)) (node (node (lf 88521357615255) (lf 87968916832288) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900732827557789724) (lf 792723699068698660) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 13208400242012120989734) (lf 3408215))) (node (node (node (lf 1543626759) (lf 1144013271063314484) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 8117206978352254140424) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 140753327095916) (lf 7449862223) (lf 7449862223)) (lf 8121131093)) (node (node (lf 46732801155093) (lf 9372062967922403770396) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458762415) (lf 78070694854670) (lf 131404458762415) (lf 131404458762415)) (lf 1117015867253227672) (lf 70927023726687)) (node (node (lf 120409073901723) (lf 806225706286743560) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 990876586591436826) (lf 1368215) (lf 1368215)) (lf 9371950412022486253726) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 1062947929356861476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 120957285662756) (lf 12819226783) (lf 12819226783)) (lf 16846282987) (lf 3457381))) (node (node (node (lf 110512261177481) (lf 7084252369413516525592) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 6493974564656153624584) (lf 97318121824393) (lf 97318121824393)) (lf 14430150867) (lf 991351)) (node (node (lf 2080563219) (lf 1080966176425066536) (lf 2080563219) (lf 2080563219)) (node (lf 1369121227842879528) (lf 129751902421006) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14967070931) (lf 70927023841401)) (node (node (lf 6241361947) (lf 1153019920025387016) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 130852219371546) (lf 12953526425) (lf 12953526425)) (lf 17248821471) (lf 3211569)) (node (node (lf 10625756967207516209176) (lf 129754385449030) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695649) (lf 120958090969136) (lf 141300197695649) (lf 141300197695649)) (lf 139104127590605) (lf 3506547)))) (node (node (node (node (lf 286727) (lf 131951597060120) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 130849870561360) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 15838576710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8855513644349823500462)) (node (node (lf 113811198713999) (lf 6862963500321660567580) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288703013) (lf 1062924286098538504) (lf 3288703013) (lf 3288703013)) (lf 16443482325) (lf 16980599003)) (node (node (lf 84122774184073) (lf 1144046258291195948) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 999880487445512212) (lf 417827) (lf 417827)) (lf 139103053766869) (lf 9482770504547611443392)) (node (node (lf 1302559) (lf 1071955127537877012) (lf 1302559) (lf 1302559)) (node (lf 8389091357) (lf 1062937480238071840) (lf 8389091357) (lf 8389091357)) (lf 15906676963) (lf 3195211))) (node (node (node (lf 172037) (lf 131952670801960) (lf 172037) (lf 172037)) (node (lf 125905424130181) (lf 16577708126) (lf 125905424130181) (lf 125905424130181)) (node (lf 128657491869900) (lf 1071986461069115472) (lf 128657491869900) (lf 128657491869900)) (lf 2007267)) (node (node (lf 1812111379) (lf 9298023790048298139676) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060943) (lf 84671925010446) (lf 61026184060943) (lf 61026184060943)) (lf 14430052505) (lf 139105067180253)) (node (node (lf 1269787) (lf 1144046260170244168) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 140747421515796) (lf 466967) (lf 466967)) (lf 69825498701855) (lf 3326221)) (node (node (lf 88521357582479) (lf 16577200160) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 90165322760228) (lf 4228341807) (lf 4228341807)) (lf 135255904018598) (lf 3277149))) (node (node (node (lf 11208302727) (lf 131954818285640) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 5903624711100845686792) (lf 15503515811) (lf 15503515811)) (lf 14966972559) (lf 7852433461)) (node (node (lf 83418980840616371656237074) (lf 1080956280149180446) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12819226767) (lf 1062927584633339918) (lf 12819226767) (lf 12819226767)) (lf 1794139) (lf 141304358985951)) (node (node (lf 981886983818403986) (lf 98415418146824) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 1071941381092065306) (lf 1515577) (lf 1515577)) (lf 53332690051105) (lf 3277083)) (node (node (lf 18144022470681) (lf 16577331248) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592305) (lf 130852890460196) (lf 4362592305) (lf 4362592305)) (lf 1941613) (lf 3457383))) (node (node (node (lf 7379454317793297612932) (lf 8264898033328603856920) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 738665111048454152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1744981) (lf 2040055)) (node (node (lf 14429659287) (lf 9298113868637915480104) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526737) (lf 693635711173345300) (lf 97318524526737) (lf 97318524526737)) (lf 16846119067) (lf 70927023808577)) (node (node (lf 270365) (lf 12013649934) (lf 270365) (lf 270365)) (node (lf 16711622809) (lf 792721500716531744) (lf 16711622809) (lf 16711622809)) (lf 15101304993) (lf 3359031)) (node (node (lf 106113677910161) (lf 120954265763920) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231119008) (lf 140749300564016) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9298240007368016167084) (lf 3424633)))) (node (node (node (node (lf 9518817198302440767492) (lf 810733704497758236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 140746079264848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646729) (lf 999920069864292432) (lf 1646729) (lf 1646729)) (lf 141303419363565)) (node (node (lf 927837190414786694) (lf 9297933718055750565916) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7315267629) (lf 8707854069482969071624) (lf 7315267629) (lf 7315267629)) (lf 52232641470535) (lf 17114816699)) (node (node (lf 10268893321) (lf 1080987067951611956) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 1153002877057810452) (lf 1466531) (lf 1466531)) (lf 139103322218653) (lf 3227907)) (node (node (lf 34636831121423) (lf 135800021450778) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362444829) (lf 120957017227296) (lf 4362444829) (lf 4362444829)) (lf 134706081079461) (lf 3211601))) (node (node (node (lf 11074084997) (lf 131952939237420) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 15973376110) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 9445732885811436437596) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567594819598) (lf 738668408912248846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14295834777) (lf 139104664527069)) (node (node (lf 10404368998033204142098) (lf 1080989269927690336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515687) (lf 87971265249306) (lf 1515687) (lf 1515687)) (lf 105785658228184424664121374) (lf 3260687)) (node (node (lf 122608365609119) (lf 98417297113124) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 1062939679261245476) (lf 8523341855) (lf 8523341855)) (lf 8255283307) (lf 3318163))) (node (node (node (lf 1122313) (lf 131956428898400) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8117233999950018412552) (lf 1384489) (lf 1384489)) (lf 1513262256791076936) (lf 16712114357)) (node (node (lf 6641530511650192507012) (lf 9371720695450234617886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 999877188910710798) (lf 131404458745999) (lf 131404458745999)) (lf 6241869851) (lf 140204578824415)) (node (node (lf 2214830107) (lf 999897532694511624) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 10335420442) (lf 4362543129) (lf 4362543129)) (lf 70925010313297) (lf 3211553)) (node (node (lf 53328528793625) (lf 7986610246) (lf 53328528793625) (lf 53328528793625)) (node (lf 8657575969) (lf 999895880608301104) (lf 8657575969) (lf 8657575969)) (lf 1639378441399517228) (lf 3260781))) (node (node (node (lf 17985536004) (lf 9298023787849274884120) (lf 17985536004) (lf 17985536004)) (node (lf 828759099802173576) (lf 96766150443016) (lf 828759099802173576) (lf 828759099802173576)) (lf 1531287650685304852) (lf 13872528070710259515448)) (node (node (lf 14429708439) (lf 9298167911833444024360) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 720657308937617428) (lf 106114751766697) (lf 106114751766697)) (lf 53332555816989) (lf 70926889394241)) (node (node (lf 6241361941) (lf 98416223371284) (lf 6241361941) (lf 6241361941)) (node (lf 12819325083) (lf 8707655924293503942688) (lf 12819325083) (lf 12819325083)) (lf 6913040483) (lf 3522871)) (node (node (lf 123708011454621) (lf 122053777408080) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674953) (lf 129749620490310) (lf 15369674953) (lf 15369674953)) (lf 9298240007367613317292) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1026906486611935260) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14765416540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876635) (lf 1153042459476590672) (lf 876635) (lf 876635)) (lf 140753663541484)) (node (node (lf 97316511015049) (lf 8264952078723155656732) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686309) (lf 140746616209416) (lf 11879686309) (lf 11879686309)) (lf 14967038103) (lf 2072701)) (node (node (lf 101715094446217) (lf 1080987068354265146) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557072917) (lf 1062930883168305172) (lf 3557072917) (lf 3557072917)) (lf 9298167940976811278492) (lf 3211529)) (node (node (lf 52228882915343) (lf 1071955127940530202) (lf 52228882915343) (lf 52228882915343)) (node (lf 8388976669) (lf 9445732852826087604256) (lf 8388976669) (lf 8388976669)) (lf 1892455) (lf 3342675))) (node (node (node (lf 1351813) (lf 837768496401563700) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 1071986465699643500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 129757271130206) (lf 5436465167) (lf 5436465167)) (lf 1859795)) (node (node (lf 14161240211) (lf 1117024659453181980) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 792711605111881742) (lf 16040468655) (lf 16040468655)) (lf 16711950489) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 1144046261780856928) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 792718201510559770) (lf 1466519) (lf 1466519)) (lf 8265145767599913156766) (lf 3227925)) (node (node (lf 122608365592719) (lf 11006271524) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 11006509092) (lf 17114341567) (lf 17114341567)) (lf 15906726115) (lf 3490145))) (node (node (node (lf 9740205143286557491204) (lf 138554572406908) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 693629114103578632) (lf 31338833158153) (lf 31338833158153)) (lf 5839167571) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 1080958479843557416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 1152999578523009038) (lf 35737416622121) (lf 35737416622121)) (lf 14967087323) (lf 9445881521099733975230)) (node (node (lf 1946378261) (lf 16577003528) (lf 1946378261) (lf 1946378261)) (node (lf 12416622761) (lf 120956614574106) (lf 12416622761) (lf 12416622761)) (lf 12987084341976450596896) (lf 3309861)) (node (node (lf 53330676293657) (lf 120954265763910) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 999895880608383024) (lf 141300197744817) (lf 141300197744817)) (lf 139104127639781) (lf 3285391))) (node (node (node (lf 1215997190170861574) (lf 6641584557038233780252) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12550774947) (lf 999873890375745544) (lf 12550774947) (lf 12550774947)) (lf 14832804051) (lf 17249018041)) (node (node (lf 13745439023113) (lf 1080969475228434476) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 738671707447132180) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 121506840682651) (lf 81371847065620) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 999887084515278880) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15772459235) (lf 3309885)) (node (node (lf 8264866511433774596240) (lf 974928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125358017413252) (lf 14764703814) (lf 125358017413252) (lf 125358017413252)) (lf 13503584176538449985582) (lf 85771571191836))))) (node (node (node (node (node (lf 286725) (lf 1134992876326379548) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 135805524607056) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 1062971565098647622) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 9297915703657241051164) (lf 96216999387271) (lf 96216999387271)) (node (lf 128655344107682) (lf 990866690986868744) (lf 128655344107682) (lf 128655344107682)) (lf 14832803989) (lf 8255135803)) (node (node (lf 10330428896601853558792) (lf 9371954890327439704108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827363070096) (lf 96766955749396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12839492372788973043740) (lf 9482770506747171700960)) (node (node (lf 120957017759898) (lf 16577101844) (lf 120957017759898) (lf 120957017759898)) (node (lf 8389091381) (lf 990879885126402080) (lf 8389091381) (lf 8389091381)) (lf 59930162520101) (lf 3211591))) (node (node (node (lf 73733) (lf 774711504548495400) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 1071977669606621276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794255) (lf 15838576720) (lf 1794255) (lf 1794255)) (lf 111830139851395718072385586)) (node (node (lf 96767761850510) (lf 9297996768450533867548) (lf 96767761850510) (lf 96767761850510)) (node (lf 1433647) (lf 6493947546356924235790) (lf 1433647) (lf 1433647)) (lf 15101255881) (lf 8389501021)) (node (node (lf 12416458905) (lf 1117024661869101120) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 122055723565076) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 53332690034719) (lf 3244301)) (node (node (lf 88521357615247) (lf 135800424103968) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900736126092673052) (lf 792723699739787300) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 135255904018658) (lf 3490139))) (node (node (node (lf 4764852231) (lf 864793392700719162) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 78074452492296) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 140753461313646) (lf 6375989263) (lf 6375989263)) (lf 8121131061)) (node (node (lf 46732801187861) (lf 9372080982320913285148) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221903) (lf 990869989521670158) (lf 131403519221903) (lf 131403519221903)) (lf 1117010369560772760) (lf 70927023595583)) (node (node (lf 837756402579759250) (lf 806234502379896840) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 999883785980395546) (lf 2023591) (lf 2023591)) (lf 1843297) (lf 3162395)) (node (node (lf 8191210140627843072142) (lf 98418102419504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 8781641061171104284708) (lf 17114325167) (lf 17114325167)) (lf 1958123) (lf 3359079))) (node (node (node (lf 6198790635083801870468) (lf 8264843990133075312664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 720650712538939400) (lf 97318121808009) (lf 97318121808009)) (lf 14698586323) (lf 1040503)) (node (node (lf 5838659603) (lf 1080969474959999016) (lf 5838659603) (lf 5838659603)) (node (lf 1369129474381430828) (lf 130851414065166) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16846151899) (lf 70927023841377)) (node (node (lf 2214830101) (lf 806234502782550030) (lf 2214830101) (lf 2214830101)) (node (lf 16711688377) (lf 140747824168986) (lf 16711688377) (lf 16711688377)) (lf 15101321377) (lf 3244337)) (node (node (lf 88521357631633) (lf 135805658841158) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197630113) (lf 122057602613296) (lf 141300197630113) (lf 141300197630113)) (lf 139104127590573) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 711654512695427100) (lf 286739) (lf 286739)) (node (lf 1859747) (lf 135805658841168) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768159698950) (lf 15972810822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762365821102)) (node (node (lf 113811198697607) (lf 7084324429206577840156) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288703013) (lf 1071931485487497224) (lf 3288703013) (lf 3288703013)) (lf 14832803989) (lf 16980598971)) (node (node (lf 10268893333) (lf 1080966177230372916) (lf 10268893333) (lf 10268893333)) (node (lf 417811) (lf 9932685332) (lf 417811) (lf 417811)) (lf 121510733455517) (lf 9482761497348356702400)) (node (node (lf 18144022454287) (lf 806234503587856410) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362510381) (lf 1071944679627030560) (lf 4362510381) (lf 4362510381)) (lf 130307497681061) (lf 3293515))) (node (node (node (lf 303109) (lf 837764098355052588) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15839158380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1810637) (lf 1153051255569743952) (lf 1810637) (lf 1810637)) (lf 2007251)) (node (node (lf 5570207763) (lf 1080973872201269276) (lf 5570207763) (lf 5570207763)) (node (lf 61026049777679) (lf 720654010402734094) (lf 61026049777679) (lf 61026049777679)) (lf 15101239497) (lf 141304224719085)) (node (node (lf 32437673615379) (lf 1144046260975550548) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123072213014) (lf 720660607472500762) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 52232909938719) (lf 3162383)) (node (node (lf 122606352326807) (lf 1062947929088426016) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 990882084149575716) (lf 4228341791) (lf 4228341791)) (lf 1925227) (lf 3342685))) (node (node (node (lf 10134610055) (lf 1008922874427998292) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 6493920521460625080328) (lf 15503581351) (lf 15503581351)) (lf 16040714383) (lf 16980582645)) (node (node (lf 83418980840616371454885892) (lf 9150341752166807830558) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 1071934784022298638) (lf 16040583343) (lf 16040583343)) (lf 6376104027) (lf 141304358887647)) (node (node (lf 981886983952621714) (lf 74774777298952) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 1153006175592693786) (lf 3825639449) (lf 3825639449)) (lf 70925010329681) (lf 3359007)) (node (node (lf 35736342749213) (lf 1062947930162167856) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543153) (lf 140748495257636) (lf 4362543153) (lf 4362543153)) (lf 68726792478765) (lf 3539303))) (node (node (node (lf 7379454317793767399558) (lf 9150341748868272947224) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 828759099802173604) (lf 90169080578056) (lf 828759099802173604) (lf 828759099802173604)) (lf 51132995624981) (lf 2089207)) (node (node (lf 10671546515) (lf 8486511172588747358248) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 693635711844433940) (lf 132503030849705) (lf 132503030849705)) (lf 9224371956933029675162) (lf 70927023611969)) (node (node (lf 6241394717) (lf 16577052686) (lf 6241394717) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 8117360113933724549152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345474209) (lf 3408183)) (node (node (lf 106113677893785) (lf 135804450734160) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231053472) (lf 120952453726278) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8855504637150434525356) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 864776900026302492) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 140754065293392) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 14764703824) (lf 745551) (lf 745551)) (lf 132507192107185)) (node (node (lf 927837191354318991) (lf 1080959578549895196) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 368677) (lf 122054918258696) (lf 368677) (lf 368677)) (lf 12618104422856248672278) (lf 16846250171)) (node (node (lf 88520954912905) (lf 1135039059573309492) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 990873288056635412) (lf 1466515) (lf 1466515)) (lf 9298167940976811344076) (lf 3514795)) (node (node (lf 52229017165839) (lf 990890334647713818) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140509) (lf 8707854082677108604960) (lf 8389140509) (lf 8389140509)) (lf 15906676901) (lf 3244369))) (node (node (node (lf 1122437) (lf 1116987275252531244) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 16577839214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 129757136912476) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 10403094675) (lf 9298167905236374257692) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 738668409583337486) (lf 11879702695) (lf 11879702695)) (lf 16711852185) (lf 9445872513900345131228)) (node (node (lf 10404369013426501156891) (lf 1080990369439334496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515671) (lf 738675005982015514) (lf 1515671) (lf 1515671)) (lf 140202699612319) (lf 3293455)) (node (node (lf 122606218076303) (lf 98417297195044) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 1071946878650204196) (lf 12953575611) (lf 12953575611)) (lf 7449960547) (lf 3342687))) (node (node (node (lf 22541666164743) (lf 1135030261064368224) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663433) (lf 81372987424776) (lf 26940786663433) (lf 26940786663433)) (lf 184723389923400) (lf 16980549861)) (node (node (lf 7822122132367603810436) (lf 1080987066475216926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715618958) (lf 9530114062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8255168603) (lf 140203773386943)) (node (node (lf 2214830107) (lf 1112511162878771208) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 1062934181703188506) (lf 3825541145) (lf 3825541145)) (lf 53332555735073) (lf 3277089)) (node (node (lf 53330676293663) (lf 16576544838) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862469153) (lf 11811733552) (lf 70922862469153) (lf 70922862469153)) (lf 13429788191944845590572) (lf 3309933))) (node (node (node (lf 17985536028) (lf 1080987066072563736) (lf 17985536028) (lf 17985536028)) (node (lf 828759099802157192) (lf 8707655911099364409352) (lf 828759099802157192) (lf 828759099802157192)) (lf 14832804051) (lf 1693419988264583224)) (node (node (lf 14429642887) (lf 1117024660258488360) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766673) (lf 720657309608706068) (lf 106114751766673) (lf 106114751766673)) (lf 68725718605909) (lf 70926620958785)) (node (node (lf 6241361941) (lf 135799618715668) (lf 6241361941) (lf 6241361941)) (node (lf 16845889723) (lf 8781442900588476366880) (lf 16845889723) (lf 16845889723)) (lf 7181475939) (lf 3522875)) (node (node (lf 106113677861009) (lf 135804584968272) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369576581) (lf 130849266335814) (lf 15369576581) (lf 15369576581)) (lf 1957999) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 131951865495580) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 14764925020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1486246157188972610) (lf 14898937936) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1153054011731837104)) (node (node (lf 97317584773263) (lf 1080962877084827676) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906250925) (lf 8781713103371979554824) (lf 15906250925) (lf 15906250925)) (lf 1108007568553951382) (lf 70926889492573)) (node (node (lf 10268876937) (lf 1135039059975962682) (lf 10268876937) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 1071938082557263892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9298154428528259072156) (lf 3227913)) (node (node (lf 52228882882575) (lf 1112485875721568288) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658630516849915559964) (lf 129753110380576) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 1105927) (lf 864790094165835828) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1153051258992459884) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 130856782774366) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 1135039057962696732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 8191147080333092323342) (lf 97318524477583) (lf 97318524477583)) (lf 16711753881) (lf 1139548161054703836)) (node (node (lf 102814874558611) (lf 1135043461646352504) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564839) (lf 792718202181648410) (lf 1564839) (lf 1564839)) (lf 9371954918371161194654) (lf 3375385)) (node (node (lf 7010483411371519295630) (lf 12013830180) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 1062939679261327396) (lf 12819325103) (lf 12819325103)) (lf 16846266603) (lf 3514795))) (node (node (node (lf 9740205152082650513412) (lf 139654084034686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 693629114774667272) (lf 31339370061833) (lf 31339370061833)) (lf 6107603027) (lf 16443547829)) (node (node (lf 7822230220957885309060) (lf 6862999535715749363752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 120955809267726) (lf 35737416605737) (lf 35737416605737)) (lf 14832853203) (lf 9445881518900173848766)) (node (node (lf 51129237069845) (lf 1062947927477813256) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 8707854079378573721626) (lf 12416622745) (lf 12416622745)) (lf 15101321437) (lf 3375401)) (node (node (lf 10625612834976808796184) (lf 122057803939910) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744801) (lf 11811815472) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091621) (lf 3309935))) (node (node (node (lf 1216014782356905990) (lf 7084306414808068325404) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 15772115119) (lf 9127378952) (lf 15772115119) (lf 15772115119)) (lf 121510330785941) (lf 1153058410315284664)) (node (node (lf 18143619751945) (lf 8265105209906579554348) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320616) (lf 738671708118220820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 68725718556701) (lf 141304358904033)) (node (node (lf 121506572230805) (lf 135799618797588) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362559541) (lf 10737991712) (lf 4362559541) (lf 4362559541)) (lf 15369789603) (lf 3350935)) (node (node (lf 8265006124671624773784) (lf 2023504) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125358554284164) (lf 1062970465587003462) (lf 125358554284164) (lf 125358554284164)) (lf 132507192058031) (lf 98965710725172))))) (node (node (node (node (node (lf 548869) (lf 702645114417414168) (lf 548869) (lf 548869)) (node (lf 1351843) (lf 130849266335795) (lf 1351843) (lf 1351843)) (node (lf 98530627489893313900199942) (lf 1071978764487606342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762366017742)) (node (node (lf 96217938927759) (lf 9371702679952213475356) (lf 96217938927759) (lf 96217938927759)) (node (lf 128655344124066) (lf 999873890375827464) (lf 128655344124066) (lf 128655344124066)) (lf 2007253) (lf 17114833147)) (node (node (lf 10330428900450345598984) (lf 9150620983040286703660) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 81369229738004) (lf 434227) (lf 434227)) (lf 12839492374438441811996) (lf 9482770506747171569856)) (node (node (lf 120956816408724) (lf 1062947928283119636) (lf 120956816408724) (lf 120956816408724)) (node (lf 3959791645) (lf 999887084515360800) (lf 3959791645) (lf 3959791645)) (lf 64328745918501) (lf 3227975))) (node (node (node (lf 1409359877) (lf 864783497096069160) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 14899634270) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 15972810832) (lf 1925327) (lf 1925327)) (lf 2023669)) (node (node (lf 96767761850504) (lf 8265006121918684200988) (lf 96767761850504) (lf 96767761850504)) (node (lf 26941189316623) (lf 693632412638461966) (lf 26941189316623) (lf 26941189316623)) (lf 16711950551) (lf 141304224768237)) (node (node (lf 12416393353) (lf 1135039060378615872) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319124) (lf 129752305074196) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 69825498701911) (lf 3260685)) (node (node (lf 105014166282395) (lf 10737836064) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 8117360116132747804708) (lf 4362592303) (lf 4362592303)) (lf 1108016365720846502) (lf 3178845))) (node (node (node (lf 9597689991) (lf 131954281414720) (lf 9597689991) (lf 9597689991)) (node (lf 11342766215) (lf 8707502788712033533960) (lf 11342766215) (lf 11342766215)) (lf 7449731087) (lf 8389566517)) (node (node (lf 83417800140907063963435012) (lf 7084306415907579953182) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745419407) (lf 999877188910628878) (lf 11745419407) (lf 11745419407)) (lf 1117015867253129368) (lf 69826438225983)) (node (node (lf 981871590655615122) (lf 98415418064904) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 10335338522) (lf 2023575) (lf 2023575)) (lf 53332690051153) (lf 3195163)) (node (node (lf 8191210140077751713934) (lf 135801497845808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 122056797306916) (lf 17114325151) (lf 17114325151)) (lf 1925347) (lf 3408231))) (node (node (node (lf 7379382255801213173892) (lf 1080949682676662296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 87970057289736) (lf 101716168319113) (lf 101716168319113)) (lf 14430134419) (lf 974951)) (node (node (lf 5838725143) (lf 9298023796645367906344) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381414440) (lf 140747018862606) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 14967070875) (lf 70927023841345)) (node (node (lf 2214830101) (lf 135799216062478) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 738678305187987488) (lf 12416524441) (lf 12416524441)) (lf 141302345490593) (lf 3309873)) (node (node (lf 106113677910173) (lf 120952453726259) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 129754184122416) (lf 869299194036617376) (lf 869299194036617376)) (lf 139104127393965) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 756690508969213980) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 140746078945331) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 17180917830) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646)) (node (node (lf 783713206245908614) (lf 8264916049926136627228) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 401453) (lf 1152996279988125704) (lf 401453) (lf 401453)) (lf 16443416725) (lf 17114816747)) (node (node (lf 88520954929289) (lf 9297996781644673400884) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 1062930883168223252) (lf 1482931) (lf 1482931)) (lf 139103053766813) (lf 3162371)) (node (node (lf 52229017165851) (lf 98416626024474) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362510365) (lf 1153009474127659040) (lf 4362510365) (lf 4362510365)) (lf 15369789605) (lf 3342667))) (node (node (node (lf 2483200005) (lf 864785696119324716) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 16577822828) (lf 125905692565637) (lf 125905692565637)) (node (lf 1941709) (lf 1153052355081388112) (lf 1941709) (lf 1941709)) (lf 2007219)) (node (node (lf 1812127763) (lf 1080981568782778396) (lf 1812127763) (lf 1812127763)) (node (lf 61027123585039) (lf 720654011073822734) (lf 61027123585039) (lf 61027123585039)) (lf 16711950549) (lf 141304224719069)) (node (node (lf 50031738740763) (lf 1080987070233313366) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515699) (lf 720660608143589402) (lf 1515699) (lf 1515699)) (lf 69825364418591) (lf 3211535)) (node (node (lf 105014166282383) (lf 1071955128343183392) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 999889283538534436) (lf 8523341883) (lf 8523341883)) (lf 7449976939) (lf 3162463))) (node (node (node (lf 11208351879) (lf 131955623592020) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 666607516339306504) (lf 15503515783) (lf 15503515783)) (lf 130856783569038) (lf 16712114405)) (node (node (lf 83418980840616371656237060) (lf 7895981169550786134046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452239) (lf 1152999578522927118) (lf 16040452239) (lf 16040452239)) (lf 6241869907) (lf 141304358887615)) (node (node (lf 1286173) (lf 135798813491208) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 990876586591518746) (lf 8120639541) (lf 8120639541)) (lf 53332689952801) (lf 3440927)) (node (node (lf 53328528793629) (lf 5369282611) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362477601) (lf 96762392526896) (lf 4362477601) (lf 4362477601)) (lf 1639378441399517284) (lf 3178861))) (node (node (node (lf 7379454317793767399556) (lf 1080958478769815576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 792726454291169416) (lf 792708306576998408) (lf 792726454291169416) (lf 792726454291169416)) (lf 64327672045589) (lf 2023655)) (node (node (lf 14429642899) (lf 1080987067146305576) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 8117261028144852451348) (lf 106114751783057) (lf 106114751783057)) (lf 1810525) (lf 70926889590881)) (node (node (lf 6241394717) (lf 1062947927880466446) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 8191147090228696973344) (lf 1531963) (lf 1531963)) (lf 17248821409) (lf 3424567)) (node (node (lf 106113677893777) (lf 122052099571763) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027619828400288) (lf 122052099571782) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9298240007368015970476) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 954848892573876252) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 999920075568562268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876623) (lf 1062970465587003472) (lf 876623) (lf 876623)) (lf 141303419363505)) (node (node (lf 927837191354310790) (lf 6862999529118679597084) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7315234853) (lf 129751499767816) (lf 7315234853) (lf 7315234853)) (lf 12618104419007622332438) (lf 16846119099)) (node (node (lf 101715631349909) (lf 1144046258828066868) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 999880487445594132) (lf 1482805) (lf 1482805)) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 52231030448159) (lf 12013748250) (lf 52231030448159) (lf 52231030448159)) (node (lf 3557138461) (lf 9445723845626832846880) (lf 3557138461) (lf 3557138461)) (lf 16443547813) (lf 3260753))) (node (node (node (lf 11074183301) (lf 1135001673762045996) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 17181335680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 130856648556636) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 14161191059) (lf 9371954881531346681884) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 90169483231246) (lf 12819243183) (lf 12819243183)) (lf 16711950537) (lf 1153060609606975724)) (node (node (lf 10404369013426366930962) (lf 1117024664016584800) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564851) (lf 738675006653104154) (lf 1564851) (lf 1564851)) (lf 140202699579551) (lf 3326223)) (node (node (lf 122608365592731) (lf 135800692539428) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 990882084149657636) (lf 12953575599) (lf 12953575599)) (lf 8255299691) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 131956831551590) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 8707529810309797806088) (lf 31339370061861) (lf 31339370061861)) (lf 184724396580942) (lf 16980549845)) (node (node (lf 7822230220957885309074) (lf 6641602578033813061672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 1062927584633421838) (lf 1450033) (lf 1450033)) (lf 6376087579) (lf 9445881521099734106334)) (node (node (lf 51129505521691) (lf 12013600776) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 1071941381092147226) (lf 8120639513) (lf 8120639513)) (lf 70925010313249) (lf 3195173)) (node (node (lf 53328528777241) (lf 120952453644339) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268019740704) (lf 1062946276331012144) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1639378441399468076) (lf 3342701))) (node (node (node (lf 147337511141380) (lf 1144046256949018648) (lf 147337511141380) (lf 147337511141380)) (node (lf 11745468579) (lf 74772159971336) (lf 11745468579) (lf 11745468579)) (lf 1745107) (lf 1693423836756623416)) (node (node (lf 7895918115861830975622) (lf 1135039058768003112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 8117288049742616723476) (lf 132503030833297) (lf 132503030833297)) (lf 68725987057749) (lf 141304359002353)) (node (node (lf 761885) (lf 81369229582356) (lf 761885) (lf 761885)) (node (lf 138001528610971) (lf 87966299504672) (lf 138001528610971) (lf 138001528610971)) (lf 7181492323) (lf 3178813)) (node (node (lf 123708011454609) (lf 655411) (lf 123708011454609) (lf 123708011454609)) (node (lf 125358554317000) (lf 140746078945350) (lf 125358554317000) (lf 125358554317000)) (lf 13503584176538450182222) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 1134992877669023772) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 16577691740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695949) (lf 1062971565098647632) (lf 1695949) (lf 1695949)) (lf 132507124990128)) (node (node (lf 97317584773257) (lf 9297969746852769595420) (lf 97317584773257) (lf 97317584773257)) (node (lf 15906218149) (lf 666610814874189838) (lf 15906218149) (lf 15906218149)) (lf 14430150857) (lf 8658067565)) (node (node (lf 12416393365) (lf 1144046259230720058) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 1153002877057892372) (lf 101716973625493) (lf 101716973625493)) (lf 9298167940976408625308) (lf 3326217)) (node (node (lf 86441664369572614550798358) (lf 87966299349024) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900736126495391772) (lf 130852622024736) (lf 11658900736126495391772) (lf 11658900736126495391772)) (lf 13208400242012121219110) (lf 3490133))) (node (node (node (lf 1006706695) (lf 131953476108340) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 639585918575034376) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 140752387571806) (lf 7449731143) (lf 7449731143)) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 1144046257217454108) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 96766553096206) (lf 131403519221927) (lf 131403519221927)) (lf 1117015867253227720) (lf 1153060609204256988)) (node (node (lf 120409073885339) (lf 1144050660901109880) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564823) (lf 96767358402586) (lf 1564823) (lf 1564823)) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 11006828580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 1071946878650286116) (lf 12819325087) (lf 12819325087)) (lf 1941739) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 6198808653873847435288) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920724719606218145828) (lf 8117261021547782684680) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5839151123) (lf 16443416757)) (node (node (lf 2080579607) (lf 8264952085320225423400) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 8707854072781503954958) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16846135515) (lf 9408965512754617893054)) (node (node (lf 237595) (lf 1071955126732570632) (lf 237595) (lf 237595)) (node (lf 16711622837) (lf 122056126218266) (lf 16711622837) (lf 16711622837)) (lf 141302345490653) (lf 3440943)) (node (node (lf 10625756950164884652056) (lf 1466438) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288670369) (lf 1062946276331094064) (lf 106115288670369) (lf 106115288670369)) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 1216014783430647814) (lf 7822176177757792567324) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 102266259734690) (lf 1062924286098456584) (lf 102266259734690) (lf 102266259734690)) (lf 14295916693) (lf 8523849851)) (node (node (lf 31338296188937) (lf 9371909854331165917228) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855234388183685070992) (lf 90169885884436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12839492374438441861204) (lf 141304224751857)) (node (node (lf 121506840682645) (lf 990890334245060628) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559517) (lf 1062937480237989920) (lf 4362559517) (lf 4362559517)) (lf 15504007331) (lf 3375425)) (node (node (lf 8265006124671624773776) (lf 129749620490291) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358554316932) (lf 1071977664975962182) (lf 125358554316932) (lf 125358554316932)) (lf 140203907735727) (lf 16107307075))))))
set_option maxRecDepth 524288 in
private def p29124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c2198d35014e1fcc3b18d5116fe0f3c0b582e500ea0a9439480930f6600743bd8d489a9700746a44c118872105c20a8c1117022d2c2e9815519912e0e21d8ac9087610e45d98d4b086e10cc20b8b831a9e358453f8a811ac7342453c4d61887210ec5d98d5118152e0e21d84391766352c5c14d5f8b8a10aa6aec5630a7d350e26d853e97070b5c2198b83079e350c3f9876305ca0a946adc0951ab3025c6a9c047014d350e20b87d10ba6350a540ca7b15022a0c692c4db0d9a354a5c1c437087210cc20b8b8316f62e0469286cd16f2355e26d8d538abe14fa5d9cbb305222b2a5d9c28905160a445d98c111a9b0b3c2e28c949a97105c6a585d30faa1ecc394843b1a9a34c403a8d0902be00ac0a78ac5154e355454f4d4d882e352c2e987d50f661ca43e887f30ec610cc6a98d4d1a9e34c403a8d0902be00ac0a78a7914b6293c6aac0b50d7d353e0238099012135366a780471a9a025a6a9cd4b1aa300946984d4f85ae029c04a8d4d854a0f441724d4b887210ec6088acb07a210cc6a187f30ec60b941528097003600740238a7f004a01cc39487b30ef635240a7817702be2ff435f8b489a930e846a3c36f1a8b17141434d4388661c8c69a8075008e05ac048809916fd35060b580749a7f02d469ec4e7028d31de20a817718ed34ee20b8d37180934e620b8b7f1a6f0a442e94d358e461f4420b85d314fe34ce01280729a63105c68a45438ce219b42a14d2f8a8a12ac28d4d2d8ce219b429c4d2b83760f1404b4d2784ce01aa689c09d1a170b140494cff836233fa255c4ab086a342c2a98c0e9a17344c255842f086a10dc21c8417084610b45fc8bfd17fe342c600855916f206c46934d29804a0172693c4210d3e174c3ea87b30e5201d40a7815f02e22d0c6448b089a2712ac21a843b159e10b42a98ac4895710bc21a843b082e344c21684ab1596342456244ab885a10d421c8417082a15142118421083e349c5fe8bff1a161b3429f8539031606c40da8b79030a2d0c0b58d21199201d458485d10e42122401c85830fe20ff43a284ab026602a406a4d27886a10e420b85450842107c2aa8d25036214fc3668d09182134966848b7e9a4706c40da8b2c9a170a24149829717a2342c5d64d2182a633bc0558cc28e971f6c3a54d1f840e0a8a640c6170c19038e09a813701c632040d04d1d840e0a1a68dc6cd0a7d346601a806a99931f3c3ea87f10f661d143948cc89a2f0a4c68acd0100e5344e21a8d11886e300a687c48901a934263528d089a1b046424480b500720352685c2c51929342614c81771a0f174c62880749a0b0f741f183489a070c5418980209a0331442e94cff859e025a0edc0f903b601ac67ec25305cd33ee38685ff0e0d33e6167809299ef19ec2614cf58f661d9a679c1a5028d33c601c842d091a0fe2638c43118e133be015816500e133b60d581af0691311e11f8c4699d700ac03b8c510ba133a63d987d48a8300ec1fe453d8a82109429e4ce7884e10a429d4ca38cda0f0465146db8cda1b6a672c68d0d6d338e01a841307f933861b4827299bf0cd419881c68f1f1e3c20e4cdd80e6336e2298cd98e561df43cc4cd78e4a017438ec7e70e3933563f987d099a712140c04cd1866a0cc40de47f78ff21fda33ec66b06d219f2667c4d7033604ca666c1ef07d9332e0558132999301c4663c0030265331624083f8998704cc660cc550e4132fe3c387e70e6132f63338c46997704740334cb98cd619f265bc12300cd2bde3358af6996b048c0fe4cb38cd60da457b4cad8c6e1ae2630c3c50c151d7632a8cac84bf097c1968c610eb932061968c810e9d329633686870dad1dae3378ca48ceb0cb433a876b0ff21fa23f5c7ed0fd532c61478ba88fdf195435c47158e2a1fba194c30f065132be1878359064d32b62ee86b68387121406d41bf837e0cfc0e14cab8cb21ae23e5c7df0f9532a6335864f194a0ccc33e4ca78cd6194c1af867c8e7f1fd439f47a18f421cf2652c5790b51328e34986da8e2f1c5c3b5832c8f8b1fe43e24ca182060cb4630873c993f09342fe85aa95ef193433e4ae982da2ba23a0c16102a62bda38ac7150e810c961878324993b047403547a18ff21e8264dc6870db132662df8c94992f15ac08c817f0405325610382808d7f13840a34323861e0c8a35dc6bf0c521aea649c6550d7a1dfe31a859887af195c35e43a7874e0f5c1968c610efd0fbe337824b0afe169a1f6c3ef06620fb262ec41d00ee31743c44c9186620cf41384c8f924a24f4373893e991b05fc2468516991706a4644c0b5028d0f861f083db0691321e1b08273190b0cf41f44c838ebe32063f6876e84eb09242d5426f84de0ccc13a4c7f805a0a340398c7d85c631ee39187f30ec531e615d860a98ef01d463ac50318e71c9c3d5c7db0f5531c62df842a98df16e42154c6d841a18fa635c11501a51d6e3d9875a98d3138c31f4c67855601fa632c4e70855313e0168c4f00e5318e15c809286cf0d9c13647838fe21e0a630c7f90ed5317e07e81de98bb1fc43904c5b808a01fa62cc7210e5b1fc43964c57821e0d2262ac7f10e89314e3a387f30e5d31463ea87b30e51313e10d8c4d8e4a1d663f387588f771ef43dd4c4b87821a4c1bd422b889a025a111c22304560082624c49d01d61322623c5730b3d241e3318667120d) (ReplayFast.packedGroup 6 0x2bc6098d09183d02be1598a7f088210d420b80af15a2342456b40af94fe10d422082b307560f3c21f82d70866077453f8435056611041d5843f082e0a44596818b036a02bc3528a12815f27ac4f380af169d2cb653f8435087e0acc59682d708660b3c6ad4b2d882e342460c43ab882e2e2c6848b84856729fc1d582b295a719646724ac7963e35545ac48fb96ae355458e43ab8a8a110421a82d7158e157c1f683ab15ae2abc0528adb02d60f3c40a869f0a2621221d5c545158e157c21a82d708660eac1e7828f02d623ec6a04ac7888210f421a82d70866307c5698b87052605ac1e78d6d11f71ca439187b30fe61d9c3a982e503c20a940c58d5a856729fc15988fa941f0a241458d4d177923ee2208435082e283c47d8ad7155e2b6c1498ac6941f10f421a84171846307c149869f1a0235b247dc43f088210d416b843309b60eac1e788fb03bb27fc501828f1a821ca43d9876705ca0a940ee8d5a91f710fc2208435082e0a4447d818b036a283c563c69f142730442e94a0f9426283c0578b5891f70a441e782d7087e10d421984171ab614fc15288fb0d3e174c3e887f318ed23ee1f68c2f142217fc47d43ab882e2e2c5c782910d3e174c3ea87b30e5201d40a7815f02e22cbc5968af4856729fc21f8441087a10d42198ac713fe307c5018ad718562e2c69281dd831606d45aa80af82aa0f3c20a828f1a821ca439087230f661fc43f987670e8a1d4c17282e7026604d40ee823d075602bc1aa832d19060aca563c41705222b1c2e987d50f661ca453f8441086a35b46698d41155d35b621e84351a822e1a669ca7f0522105c56385d30faa1ecc3948cd3086a10cc692818b036a3504597815f1ad9334e21f84351a822e32563ca7f088210d456a8a7f085a1a6c148843f087a10d460e82d70866136c28d8515158e0b5c2198b8d079e350439487b30ece0b941528cd31ab536463d487929b1f06d469f4d8d8fa21fcc3c94ac79a4a06ec56348fb91f60a8c16785c5040e0a1c6ad860d036a312a556c42d1559360e601844515912ab655685149aeb1c9c3aa81e2955b122c23d8aac9ac31f9c39d4d5d840e08da69ac5c7085534be2e485c70c7d2d363a287f10ea12d161678d6496271b346ae4ac789b6157c36685150a7219c423184a109061c1c1f3832f155b10ac553c5c30b8218fa53fc41714fe360c5fd4a818362346a53fca7f155a10b45408bf1051e1a6c21d8437158e301434f8c090ada2a9c21484e11a6a2d1403a87290e421ecc3f887670e8a2c4c585817f090a147a589c433082a02ac6b3813703160dbc1c082e5054a2b3e143801d012d2a9e34d84150a3614540a7817f02f611ac03a8b0b16262d12540c28f0d36105426d85610a3614540a7817f02f611ac5408b07169a2d02540c4db051e10cc21d843915022b2c5668aa7153e1a7c03a8acf0e42346c3f8818b1ae92a0621c828f082a2a0434f8b0f16922d3603a8b13805602ac39087250fe21f9c3a2873b1a5d2a0621981b11a9e148420a8a8100ea009439087250fe21f9c3a2873b1b1a34945898d611699363620a8b11169635860558d2f826e0e140664b81884608dc18b839d06de0a1a556caad1b192dfe01a841307f52ab65f8842d05ae10ec5c08acb16fe029c5564b7f96fe0a3c21d8acb14fe1a6c0238d2e970310ec26d842d14fe1a6c34f8d61155a2b3c2af8af389021452556c43b155a136c1478a7f0d3610cc57983cf1a821ca439187b30fe61d9c3a982e5054a2e0404a4d6194fe10b4147869b05ae029405380471a5e2bca669c1b519a534be1e7843b155a136c2198d410e521c8c3d987f30ece1d4c17282a5012e2e060c581b503c215146978cd30a292bce21c8d6117012ab6579816b155936366888bf0980f1e745fa844317dd1e7621c8437180d1cfe39f879c9b1713942e1842a9b1305fc28b4d7d9afa29f253fca7f17e1361e27381489b0b08341434d1b8ace346a36ac6d50a7d360e6848c0a9b031b343064d7f8c9a1af2646c42d191935f612c8bb09af7136c6af4d79840e09fa6bbc207046135d63a28d669ae70d8c1f34d718a92140a6b7c36107d135b620a87cf0faa1fc43d987450e5204cc00180769ad70c7c06c4d699a0a08026b3c415199534ee08a80669a6b057c5a24d2387920b92683c429050d2ece235850496f3139c0a64b2d836a3552579caf3036a05ac0af8b2c95e7053c0b5817702be05c45bc8b2d1aaa2bca5c1c7db0ef11cae3be872a94ff105c21d843917662e0c53f8acb0ba61f543d98729087610dc5638c11155a06a45538cc982be01d25bdc4810a2d29fe5c1818b086e105453f81b1034a34ec6648b4494ff10ec21c8bb3086e29fc5bd8d3b18231f543d987291a8129fe69a8a7e8eab1f6c3aa4a7f887610e45d98b83031606d46088a7f1a4531de3b182e494ff0f3c5c1818b087610e45d982d7082e05ac53f8c770ba6359c6848b4298ef2ff42aa8c7694ff105c53f8d07169129fe20b84151ace174c53f8d2100ea2c3c39487210e4600c43d987f10fe61dec3a28753074a04cc0ee8317015203e424280d89acf10543e78d398fe21d1409a82cf06de347e2e282871a3e0a0a691cb830316105469c8d231993057c66447a98fe61ea269acb83036a34d26b2c5c50c19358626d84331abd34d6029843b08722ecc5c1818b1822)) (q (ReplayFast.packedGroup 6 0xfc03f4c49816a0352623c073000201fa603c2ab18b52d160cd8ccf159f002403e4a818b5e0aac2fd49f38ac2136c224853e8ff3098c13483488feb00fc3f9c7210e5a01fa3f8c42d1b651fb61b787e7889a077212fc02504bd1f6e31887da8fcb19c462447e38056330a3f0c4351a951f7e21a806e8f870a6c6d847bd889a27ca3d9c4491a351ebe2268a808dab112436a47a58cce311a3a0c1590e81168633385a08b47199c2d1459f8cce167a1b8c30906e1125633484948cef198c33b46738cc619ca24bc669092d1b2633286c8881b0fc4206440587e21012205c3f1081510261f88408863b0c1c18e440787e2101a3c0c781180d1e7e2268b448f3b112c5674781886a1e723bec4491a491dd63c087748e871e043a147398fda1ce239bc77d0e6d10763f9841c80271fcc00947578fe61d5a26cc7bd09b11e6e3de879e8f1b1f7c3e1478b8fea1f82058c7f501611d363fc874c8ef71ecc3bd47138fce1c4a3c3c7e70f0d1db63f8876c8e1f1fc438747898fe21eba312c7e50c491dc63f1862489b31e9426c44618f36118220ec78b08391dbe3c6841c8edb1e2420e432d8ee20cb239cc76f06591c463b6832c81631ce405840138e22004a389c71300251c3e387801298b7110462d4db3806a0fea64dc66d1935327e3378c9e84eb19bc13a46d78cda1b5a36fc66d0dbd1b6633686d88dbb19b436e40bd862a02f2193c30f064d16a633785a88b4b19bc2d245a78cde169a2d5c66f0b551276338849c85a311341684c99853e32626d8c09d0572069404a84271929330e0ac80ab198601da6d7c29b1929045e1a48117063e034a6d6c29b046936ae118865d195d36a62708da4891700ec216848b1b4f165c1ff4da58ad62dea669c4df19a5068e1348263034e068c1a44b7b885a2dea2bec57d0041368e20f84250a2d368615e83488fbb1ecc3ee4d9f885a12041ff4d9d85360ae4103827f192a109c2e4837b0129342e2268d0a9b3700d421684811b33104c1fc4d57822a355a6cbc3df1afd365602283f10e361cbc3c2805b00ba01f403f840701c20ec411e825e9b271a341424d858e361cbc02d807d01f2062c0fd4d7f8092012c1a44d579aae035212fcd2900b60d5412f4d6d8b06175a6adc32d0ede1fb43af82b09aaf006c0324d4b804a352a38fc77d0e3d352e6a4806e8d7f05ec35f4d498f261c8c038406f88221152036c06d002a01ba35bc6550d6d34fe216848100760fe269cc5c505760a02672c6a50a0508ee0208d28846708ec00c823285a3013c168809288cb11942764cd389ba18fa625cc4b1689301e603843d087e30823b9c32d0f021dca641c7091afe1c2a3a3c7f30e8d31de2e38d8498230d2402782c7012d0b8615282e0959f139c0da8ace97031c6c391c7f30e452cbe01d83fa965b0c446254acf828e2b1e00d809094ff1a4436d4a138d4a174a507cc7b05c9281e165834893e71b3c169860c86f70c441df837a93df0b3c11548fb8d4a21223edc6350b8616a430847d58aae140a3e9c31106f51f4616785c505011f2618b80d88e77172431f40af94fe02bc39d4779824608023b3c11903f51d161e883a08e7710d42208ad48643081c14240e38fda1f22057c0af14fe10f421a832101c6062c0d881a516a21cec0af82d7082a01d469c87208757171414140e394fe02bc190843d086a10cc6a780e3029e0eac3a2815f02e229746aa8a5087570eac0bb8c128757053c0af817102ee0eaa3a2c14f0e8a057c0b88b511aaa2c5a3a2c779086634943b387448ef3053c0af817116aa355458d47678e761a7c6a84745829e057c0b88ac681c729fc05780e30ef210d4190873b086601d439487b30ece1dec17282a5012e00743a28d488ef310d421e8c1d086a0c8439d84330ac2136c69285430ef2280403a87290f661d9c3bd82e5054a025c00e87d51a911de621a873b0866105c47d85d30fa21f4c3f987db0ec61de417282a51a96025a47dc43508661a6c34f8a111559038e21980af1a9e29fc21a83210e76105c07188fb150a342454548fb94fe02bc19084350e7610cc6a780e30e8a35446124745886a1d143528c248e8b10d460a40e387a210f421a843301c62a1c6928a8e8e770a4450740e387960f341e883c9087a10d447d8c1f18463544012856d00ea1a6c1c087210e461c943f887f30fce1d1438d873b01c62d440bd84e10a321afc0fe846b015202d407c80c9162d038e21a843d13e627bc02081c908821054071813704aa02ac02c8acf162d23ee1e884350866158426d8d250a8630b45088d510fab1a6c5564321887e10f421a8417185630840d88d0918320c840a7815f02e223ea190c417086a10fc6158291086610f461081b11a9e2a3401280730e521ecc3ea85d10b061c943f3873b0e461fcc38d87210fe21d143bd87671aa21a7c6178d091832355c36586d109b6158429d869b141a282450382e505ce0a941298259012e2efc00a801d009e013411b8b8106920c8428a8d351417118c31f4a07887a10fc21a8c210ac201045038a0b0392110420a83c9079a0e041e583911426038c09b82550156016458e8acf81f205fc0fe4a1396ae05ec35f81fd11f602a407c80c693d70a8c16789e78b8a34723f0c7e10c490b8612982e087572d3c69f8b148567006c0a641dd859e171456740af856629fc21e8435082e) (ReplayFast.packedGroup 6 0x3d5e14d82070852138426f8c95050a0adc3e94f2b8ad23caa7aac69b0a293d4e27885ce9ea3109c6738539078e1b62781cf0319113d3e04e81b104013d3626d8f269e970a9462d4f498852145a7a3c55f1c213a960138ea488ff123c23f4f459e8633647984f43804a3d060b680709e7f1c7c2294f3d824a04441a44e118892384279dce070e313ce60bc8c8a9e6f112c0d880909e6b1ac42b6851b085217a23ccc7370f313cce3b687909e631554229471f8e3e1e62797c6cd0a793cb60208e57804a395a795c6b10a293ca62ca82a107fe39f42f647878f0e1e52793c44b0a753c9601285d118a201ca791ccd900e53c860d88d1a9c4706c47114f1f805601ca3b0c72d0ec1349e67a82e68237046c6934f1d8e5a3c3278dc01b00d53c6627381c49e2f16e43064e7b8b8a39ea08fc11f01a93c5634687d29e27122406c4f118036036277bc4e51ded3c3e27284e31df51dbe674876e9e1b0114220807c9e170aac0404c67888e319a784c69d0aae141a1a7c34f0ce53c1e3c487a69da702ac7694f058d260f0436c47bb8f761dc2781c3bf02953c0627584e91df53bfe2e08e1e9dfb160c10e4efb8b16164431f4ef99c363aec39b87ac9def17242154ef5831a352a779c55d0a293bc621885ec9ddf160c6274eed83163222775c317042d3b5e0238ed69db300d42178db307f2162c73e8ed91c3d3ba6093811306913b9e3918cee88eb136c218855d0a2e120c23a8ecc9dcb19542cc4ee389b631c2770c4430ed936860488da101253b7e1ae83269ce3081c7384edd8aba145a503c2c7140d3b6e0dc81bb069136861e18da09c37152c70d4ed989d610aa76bc09b18c53b560be80b502951dd638d87231b6d18963ba86249da7063c26b81329da315a428a4e5782ca395c7524d6b823e35aa767c04d009e0d22713c42f1c4d1e6e3cd87709d9b3a342154ecb885e36626fbc039085e37da5a6cb4d03bd3b266e38db29c0b134c0c68e0502653b1e08d8d7e9d8b047c08683489d87062c03e4ec18eaa1cca64ec031193931260be8c489d77111475d4ebf831a359e6b3807c9d7b02ac0644ebb832a01f275cc0b500623ade242811d01a93ad624c84689d67366c0504eb1808a11040c681531d5f01f462c80709d5b16bc2e84dad840e36b2755c5b91bf9389e2ca8e269d5316546da4ea7807e016a752c0fd00b53a8e2e28dfc9d430a340394e9f841a1602108c21101993a760cd87e29d370ad41404e99888a066c0404221816a034c11080209d2f1a341bd4e958362112c6a74e93813211341688ced1a9d33e62268cf89d23121406b4e8f8ada146a689c44d1a253a362de85bb0c7d3a2e06980d50cbe0c92744c65d06513a1e14e8d389d0b02ac0ac8cce9d071024740c2a50b36182a73fc09f006a10bc2ca82a104ca0ffc11982350cbe0074032811502420c9a73ec5bd0b76387a73dc2cf050d39e6217842a9cef11146614d0f8072343a73ac29d0bd92cbe2178b2e9c9f11147274e73816e11a2597c595165d395614682591caa08ea06ec4251b49035e06e801701ad39c614f82349cdf137c27087d29cdb0a3412c8e6b9a662e046944e698b7e0a741404e67824a080a732c6ab0c7d398e0d280969cc310bc2c5859107e6334c28e85db0855397e274863e9cbb0b3c64c4e5b834a377a72cc1591995394672880709caf2e040384e278b720a847134e55970234ca729c7231a653946392871d00b5393e0cd807c9b3f00ec2ca8d9e9c9b0da413640d1853e0342725cc5918b5392639180769c8f1fe40324e458e5e390e39180749c8308d411c865706b60c9a71fc35b0cbe0c9a71ec01507f538ee34d85e89c731c8403b4e37807616541ff4e35881e0fea719cc5900ed1a1e386870b0d0e1b7a718c09303ca025a717c3c10d261b7a3e5c41f084e17b2196c7cb065938b613788249c57024402683489c5312241ff4e278c2a17b26f2c4471bc9389605481369c47112c29f4e2185723262068c03b085e16541ff85bf040e195c11c823506b6034270fc477090e18fa70ec4d3026d386e266850098af048462b4e198e5601c270bc3bd0fa531b609f84e909d631b41424657885e16442f8865707fd034606883269b3300d42448d989c2b195c35c4e138f061c62708c6cd0a71383e055815d0265383634b837a9c170d24704c0ed01e20082703c72d00f938163a5873300f9380e34e85d69c03006c0334dff840a35126fec44918c937ee3e98c769bf3103c6fbc48907f137d6152807e9be70fe46f8c65b0b3137be21487b29bdb1a742e9474985020a0c102836f0e261d2409b4deb824601b26f4cd7f00c9379e1f281fe9bcb00fc6334de3803600746bf831f046e0fcc06c4de187ca027c1004ddf82f232226eec5650a75376e308853d0b363766248840c9baf10946eac2b90129374e269813488ff11fc31f4dd1895a080a6e7c173005601da6e6c03907fd372e20d85029b9305e46244dc78b1e165c31f449389ce1eca230c46d092602b42304dc58c9e15e42cc4dc38d9a1c22087c10f0ff1045e01b81169b7f31542698dbf0265370662a84d3026e36fe007876c9b7b134c6ddc0ab026d36e6019826500c91de604f87789b2f0f646cb4db7804a01c26dac42d007212341ff4db189ae1f8a6a5c03f00f934961498d329a370274162844d01290846108870e9987))) (q (q (ReplayFast.packedGroup 6 0x138426f80f102fe0774287850d09ba136c1888f6b165a1f4c3218709067e0d0419882cd0402184c30b8cd3064e1844051820d0af20a0424e82a300c613020eec2cf1c623d7400a801d008e013c1408d4506222cb43e98c4b0c220cc4309876b054616a413982370c560c9a078c4df09c2109407882cf04f6322c0ee86b10c8a383479a8e06880b1d2c393807684f710a4212866f0cda1842078c40509c2136c2858fbf01e20efc13d82779c12071a078cfbf0a1610147e184e109b63ef40e3834701e203b4703827700413efe20284e109b610a4706828505060c4c10682cd038e0d1c7e3450b89c2101421480190a163834142450b9f7e142c20284db09c200647e281c7068e0cec2148e0d1a8a180c74f8fc799a63f0e35784830a313efe26d840509c200647e281c7068e0cec79a8cd30af2109426e84df08523f0c30582bb1df608bc7df4fc3845e3f0a285c4db080a138400c8fc5038e0d1c19d8429084a142c1178f3519a615e43038fc38c26185c7dfcfbf006a028a7dfc20307ca0a8a79ac6af0cb61462285c40509b6138400c8fc5038e03cc2148421084a3f0c3068f3505763eac2858fbf1f8d01ee01f807a9f8f080c38084c29f8b0f0c1df8d449f87185c3098019080a138426d84291c1a3efc6a28203059a17f438181c71d3e146419d83470906334a7e0c7f70f6d3efe151803301453ef61a083c31c0d0e9e16d823d074d3eee21d8080914310ec22a489b913622841c288b480c700cc0318d5c8c8b10a421086130bd10d3e322834e9f73056c77d4fb7886a1152561cb41160e2fbc74e8ac29f6b10a42128fb38cde19b43034fb189c2136c0adc99712d6289c0ad89829f5f0cec7d6c0511a0510162028fab890214627d0c4e109b62d845938c3b15c6056e055815b1e653e7e3968c5a913b22f444e838511453cce74c8ccf98a6333a703cd4518ee0c4c66946f98c0617f4382440583fa138426f864303f610a4212850b0d5e1c0437c87030c0e18341528405098525be4b78c5b13c536fe6bf806a8fcb005c00a80f6880b19bc2cd84dd09c2136c2148491093a0cec07a80ef19a6083414280210fca0a240118061081e10143908072880b1cb42028ae118b6300a202c7830e5a36fc564843d080936fe2228cc31d322982645c4df09c2108421282cf1eba07747068d1e83bb07f432181dc895710b45dd8bc309562da42aa8c8b0f263cca645ce07085e3e845e444ab885a2f0c5dd8f9f0a8e2f1c2558dbf15fe3dbc391879308aa322c55b8e951f5329b47cec4111761322e2168bc31b7e2bfc7b787230f262eec7cf84ab08aa3ea45e58547178e154c5e687290fba1c84645842f1792108420f8f9d0a7e1b045408bb11752104453681231bc13ea62168bc317763e7c2a38bc70aa62f342558dbf15fe3dbc39084210f661ebc7ce8ab69f3f3e7c2168bc31b7e2bfc7b787230f262eec20a84569f3f381c2168bc31b7e2bfc7b787270f5610bc6728bc89d6f16bc21c876c9b7f36fc2168bc31d6e2ce42698e07085e2f245dd842105321a9403a87270f56140c2a98547179a2f1c3d98bcb1f1f16bc6844dbf885a2f0c75b8b3909a6381c2178bc9177610840c58f8f05321a9403a87210e4e1cb462a8dbf0f5604cc2d7850300122f2c2a9854700fa2f345e387af156d3e3e21d8437156e06c45e34eb79c0e10bc5e4842d17862eec21081790532322403a81a91f3e1c8c5e387930a8e115a703c42f179210b45e18421029e05cc0b7816115fe2da459c8eb705323224536818b1f3e06940128ab700e6343601f8e070e41322e2168bc3084234347c7814f02e605bc0b08c8b15fd3e9e22c85d11f4b103c2c183fc9f471b346404f8f885e2f247c787931f431c8c7cac29900e93e3e2a28bbb1e673e3c22b4d0d978e10b45e18f33029e05cc0b7816115fe2da46868b389e6715142168bc3099a2eec2178bc9086e3e542818f7900e201d400385cd1e66115a7cfc1a503522adc2228bc6959f2b3c0994f9d98aa1cb40c581a900fa2ce40048f9b82c2134c0994f9982e63dbc7cbcc730a013e563d5879708ad3e4e26684370839322e59c8c8b16d13e465dd8f8f886a2ec27c4c3e502463e227c6c43b1a953e2e02284089f13027c101451f9eee34ca28cc5190842147a7c3c153052601d27c2c42902860a1a7b9c7230e5a3dcc038436780ce01a412283669f071b0c2994d019a0201da7c0c045080d3dfe27381a90a753df61f88bb09c1f134c7074f7b8b7e0a12745c44d1a9d391e08a803107b20f7c7458d7f0166391a7bcccd908ad3dde012803f198601f4694805b0762037c16c823d04bd3dd60b58b689d6f053c05a803102ee3adc5e14e47813e391a7b9c00100f93dc614c80729edf00ac0b9807082c7058c28145f38082101a074c06700d203a43fc45eb8bd6108c2f947bf848a09b23a1c7430f7d1a2e344868b08550b4e16981af01291c56216842a8ce717146d74643876a1f4a081c64302061c543394f6d8cb21a343e98331077a32641924f6b82760dea7b4c43b08aa1e6403f4f678b7217ba6b8c4cd1ae13d9626d844908553d8e66986ab0a293d86016829700e53d7e22a84170ba111462a384509ebb0ae42e2844d1a26346c215801d034a38346a24d9d8f8636727adc0730e461e4c3ef4f598ad605ec28a8b2d084a18423c3c7870fbd) (ReplayFast.packedGroup 6 0x13342824e378b7e0a02706c42f1c6d050e0a18e0ca0130a2414050078a9e114a298c195088a152c26685309dc310ec7984d0b888a01f23edc4cd1dc11f4e023809b1a15183e3ed87d28c13183c2138608a00b02d40a24605893614ea300c6010c0a10aa339c2bb0ce5071e07981c6a0070d64800c65906491b261e286dc8cff19fc3644fff887634366868db6989b313410e413389a604cc66080749ffb3b9c3c946838d061b223bac025007e1dd402e4ffb87720faa7fcc35f064d3fde1af865306493a0e2208e8297072e0c3934ff58e3a016263dc2e518f601da65dc03119753fce1738c7b00e93fc636881b30a7d1cde327867c8a631cdc2984fef82da01d2098c18d02a6020439787230e8e01c400181309fdb151429f4feb85c60d441724fe9851e3f9e0bb80749d4300b47504fe5851235327f1c259051a0b9a386c4450e191d863b082e29fc3155422b4e2586de389262fc16918bd3f261e88fc88e3f0104208871f0fbd0d761ae83229fbf1714308411b8066046a7eec09f1bd53f6e1b9827e9b2336442814fd98086064403e4f3b9e76016a7ebc0f903f93f560198dac9fa716942d5863518ee34d419e84e70fa51ed62bc85a48e6f1ed439b807c9fa3062c07c854504011c7e38f805c9f9f10443ef871f04753f36269818d02693f2e023826904c633b40474fc98d420e823f1c4d30fc507e60d381f89f8f139c589c44916253f0e059810b01b104ce0b081328b2731cc03a458d8b26163431f4fbf889602427decf791edd3ee62a38fb1886e115a7d0c03507f9168635285af1a0115ce11f85730b413e5e21c845686430a7c1904e83808a1cb43c18e8300fd3e06269815702653d760b7854b099a33927acc16b00ed3d5e02084089e7f1a6c2e74f35852601ca799c58b0b22334c28a4f2b852634c274cc16d1c33140c70c87ac88d302ec2344e499f2e01d2084c4311e550406084832b0201348e0158d229c0f17fc3904d5d836a0532261c0f90985348e0388ce1886a079a66dc2f91add322e0af85fe99033cfc02d4b45823a1322203c43f080d2b0e00f801901b12b066ae82a2957b336c038467584aa19d21b1c36307d52a9621c8454928b10b41ff484385ea0fb2411c03507fd202e2208f808e9710ec229470d8336352a381c17100e119e614a80768cc310b41fb4645878e1b72285cdc700760ffa202c03f1e7601720e1c30f062a070a0f6c0ab0056101409b415b965a1832078cac903362d1a031c48101e2018a081cb2d0c2103c608186af0a1e1ac428584dd09be138426d84290842109407883ff02b63d5c6e3834706823ed413d8703059e028c0e381fe81e31abc35884df09c210a42128019007603c433781ed1c0e0a045968c81054507b615d82cd05461f4c142415b8b3208342bc80f182b6181c3058b2d01e1056e30b86f70546184414282cd0fa5018e0ad806309be138428c882319c207b43868cfb0c26347a285c12300c5040e031812302050fd60bf848d0072036a081c62f0622142c16782bb062610a414283390676056c26e84db093a3ebc01d82a30902040c1fa84be897b10ec03f44b592ca00fc4a2415b80c60464335867900c60dac2708429084a044425e84b502b6334c0ee8c77165a183437f8c770852108428c8f590af20fda0eec2c9059a0d220adc6790622136c270850b059e0a940ad41038d621912078c28505760a8a031c06309c2137c078850f1016040c16b866101e2053c08181dd052601d43948cf500c6143c15286791a4633ea0eec0f102fe1094210842909c2137c0ee874b054a202c7d0474b82060b5c405806309c2137c078850f0cc3347c33c8ce08207018c33c81028bff315439684451689143622a874b0f2d079e391879308a9040e081880b00c6138426f80f102fe143c28686611046338468f8cfb07c6122c19141039016018c21284210852138426f80f102fe0774287814f09b6193c4118ce11a3e0a940818abb17b62cf45ef82991585040e26d84e1084a108421484df01e205fc0ee850f00c6193c411880b19c2347c67d81ef03ce19742c1850d029e132c0e486e1160a210c2ff8102908700ac03887230f261c8462a872919d2322c5528abd15820a640558e59026e10dc2eb838508ae14ac4214c8b8876322c22a4ce1965a190c383482387ca185c386480b80c618bc31384df01e2143c26e8efb0c89040e41f880b109e208c42c834d0186037c0814c8b881e1322117c6131ecd079e0f38f6b19f6347a031c425084210a427084df01e205fc0ee850d00c6142c301822f0a1e14340bf86030c8a0a9426e84df09c2136c7dc4c4b86360872561ce991e661cbc0018e488c0719c433584c2845f1094210842909c2137c078817f03ba018c70482850a160aec1518603045e0b2426e8dc71b363eba37cc0ef0041180e031850b057603c42148e09050a0a8c144850f02fe322c15284250842138426f81dd029e312c37c82370046338474f86030bfa1c241e484e109b6132c03b87290e4233d43968f3518b62b0c21d8cc30102296c0cd8a7a9e6b0b9455f4ce1854a05fc7d88cd28df30aec16484290df2334c19782728df30aec1648e9f19c21be2625c0630a160aec2148e09050a312c1514e09862608346694c8b995e0c9c1af8cfa9897108407880330a1a0ffa285c27b1c0d018e21284210852)) (q (ReplayFast.packedGroup 6 0x27481d82c10aca06c484b8f37009e112c79e8ced07be3d3a87ac2b91b5d43ce04e82b9207543c6222876ca1df1a7483d50ed8d3e41ea84dd09b0e5143ae00e801900cd3b7e32e8edea1d31eac28246b58caa1ad27eac2651fa9439e4ad89570691439645486f11175407e04f901e9b73365c6dc50e38b5e173a870c17f217d437e0bb8b209e7700fc79d50dd8cda18223ecc7d9154913fe20d84fea00304640bf8485200242fa86dc69f10b5435e2d790d69aaf05fc6ab50d9893606b429e50d78d3e05c468050d5816a424a5c1cb830741434e6998b811d4d434634f815f1a0137ae04f82651bd5433e62d8bb0a19b19ac336870a9e4b16bc792425f888e00fc39087250e5a1c7403e807f04be016a865c07321931c8c863c793114103ee07d8350948705dc52150c58b061752861c4eb029943060c58de0874f05dc1d3506f82c21dd2156c18b054a01ea12fc0df07620ab412f47d582da1a743ea45f78cca199c2fb4c7782fa41ba39dc28718ee1cea0acc15900e1427621c8f22a027056484e8e389d27152c8094121808e02640908e929b1f05f46c750858ade1c22059c0b3210942fe2b584850a3142de85b8b18a17b04642b5817f0a3207f480180d6a12704642429092a17705cc34e8d00a15342a426450b9963230746d88b529ad700dc6b55053887a414a85bcbf117123cb454450b581da0a1a859c30f01b142c600c901c8b6f158c79744d58b6e13543b650af849a16aa856c4e102991f9624d87e4a1571c8c3c98fb0a153118c24e4c7d98fa3cd226cc11d090a1322056c0ad01561362853c1b5030142961c082e48b93172414050479f6e1e4c3919046a147338403950a18f263eda84fc033196d42762219052a13733a47565099889606c404b4d698ade35a2307cd45165a183a84bc6710cda14f284ac2910d4a175a081c2cf040e040a849c17f01a9058e3528162a1233cf468281fc9a8f081c6a3508f965a347a67fc44b19fd1afe0d286be824300cc0908e5ea11b19ac2635001a002035a845c3c90741420e1e88b8e8fdb16bc21f876c8ee3062c3f643bb87761b7223cc4792105040e0818d4489b313643b85089831e135c29950879d3e18fa842c0b50381420e05b8eb4841308242c04197832e14ca840caa5153141fe148907d8d4a41ee2d785d29de7136c34d8ef2a0f31134336866f1fbf0b3c7ef4139803e02a409c4ccb8836332a05cc0b9004141de36685630e1541d6018810b01660352839c04713dd099e1338261069141c601080b3140d03de08580b301ed0506049842708960084143808f01db03b40a0506d8066099c8364a138522284a563c44b036a2b1c0a64dd386de374a665c151199504e66a381389bff0dbc6ff4fed801a03323ecceb70f2117ee2d787930fb23e5c2fd86c11fd941be270851ca0db0c7c118506b8d8624a27fec4e71ff905061df814103813b562708ed4a0d3155c833c3d303c12cc60b5817115e92ba602380331a051d063a08ae902ca05cc5984ae98e822ba4577506582d605dc5c2506383123ff40c2506189a6058a159c1b5056608aa82fc421085217ba6d0c04f1b41417616080949493057c0b88a48a0b7027416081af011d3c8e79184549ceb16fc73a4b9b8a8e154c5cd5059972605cc57c4e1b82da386a82bc4310bd210a428a5037883e40da82ac43f0be5414e26b876c96a3134c2668b50826b135c0c78134a0a316fc15c828282970c54188814a9867153c2ac8c32a09f16fc2f4504d8ade07f2825c44b036a02441758096a093081c70b4e5f84ce0192275c4eb1cbd34ee02380991a75411e14780729c2f0a1470b82809edb08e47b685f09f63153c7d850458e4640fa821c01f0289410621084290be140fe3c98fb8a07b3de4038503b889606c404a50398896025a7fec0b502993f2e7fe84589c5719741924ced99da38aa079c67101e60d2217fc2ff06020d841384ebf99b23f820fcc09f03f1043e04f810e8b4302647e543a7853216821a8c351074d38160a88ebe82af055c7024c6d885231b2623c43b188d04ce0b081329d3b135c74e41ed82b207b2230c3f108c13f360ab8fcc9fe3159c7f84f59804a3d62664c29919913ebe19c8fae80c715b40314d9d813a36723dfc3690f7d02c618680b09f8711346af4f8b80623f0a341c4411f150ebe1d7868285a711341694eb589c63ad2249c1a9092536f60ae8dbc9a57112c69543218b7e0c8274fc5c71d3d40de21385ee9ddb053c7764eb982fa3ae281ac5bf0bdd0c260b08308a0670a2469c4221806202d469d811502f2027c03580d306b6088413641f9806234ec08a8179021e365c0fc5031806204546e44309861a0c2470e4c6198c2181a817c5610a2d40b62a98456a0571a6c2eb50298aaa14026aac17d1aa90c1e1858307005a085a813c4df1df5409621a84111ead408e26d8ef2821f408c033810f00d1408e025804918ae1fe40365021899a3e6269dc0311a75407e08a8db89bb3166c6ec853aa03b0a8c140501b9fc233647f74cb7808e026465b50198062355a6c2c03f1b09405e1d8823d01be097a228c43708a13bc62df8ef0a00f10dc8035015807e3aea809c4cd0a053b4e0a88ed29d7b054475e471f8052096438f421b8016086a808c3f1099a10f43b6500f8b060fda714c0391c513ce62738f38a01b13840bd8da4a017) (ReplayFast.packedGroup 6 0xb47914789954a1e4c3918cd507de0a647f78a9087df36d42c182991d5909d6058905a81ff09d43da83ef046902c607f80b08d8f0a5c84e459d88961b1a07fc16b0fc1039607c8c48816301040cb80bf087e0fc48138039004a315c897836f003e081470489f713f630547a187210e4a1e0c3c4870f0e3a37dc244840f20aa102402d80e50b3a03e407f80b101aa04ac0c24e09885e38a44fe8591007233c4246840f1c1231c42258025008205ac6db87210e4a315438e805b183a03e409a8c4916a5409e0cb9027184a05ac01c802507e216bc14c80710e521c8467487830fda43b42658c29182a1a9480884d30912175460e8b530b06112c0da856307fa14ec20790e2a04f05ac2468db5085a160c612802507e216bc14c80710e521c8467487ed21da17542658c290d363b4272bc595085e38a2363c4db0aba34b426d8431090a11e481186b31d99065e363819720b51f6e0da8096832f1b1c0cb87db17122c640208e571be3103c69f47db8d8e2c6401280410d8e065c1f8904b0b5e2e2407e91251cae33bc20789fd13f2305439487210e4a33a43f687db0e3a358426584d3183a01645a98253036a409c22585831be230a42b1853b0a7e12643658dc6a04f00ec2a0846b019e0c5c813504b8d8e065c0328c25165e103c85b5027846608dc00e904a9e4f139c0da8f269f97371c05d8eb49eab10b4245803b128a160c2c785cf19a63d52363c197087e01943638fcb204e103c52a90511a7e2a42828c5551f79409e7db87930e4633bc52a4fcb887e10447a28f2d004a2c8417584811c1a0a6459346c780ca299c20880250d8e2e747acc29921391b1e7108197832e1b1c5dd4f3f8b063cfa363c06514da10445b48f2d15fd065e36387a3032d3bf6345863e949710bc73a47a380520a541754533890215a430c86b10212415c1aec4dd204d0bae208843f1e45065e0cb8b88843b063c76984d70a65065e58c86c70f4603f48928029008206241ae829506361f4c1758f59032e1ca43928727081e1d6c3bd8d610eaa059c067800d08d608742c183f707fa107c21180150032025c0c5828703be0dbc1d184f718291e8e240804116320a547ac87251ac21ca43ad802901fa0c6c0cb8167081e003477e86608d8f416c3d186c700ca299a3cdc5bf1cf11b1e363843f005a019488480710e461e4c89c842f14aa292c54d44718f3611c23d1d05b0d8e01943d18a669dc7112c7714a4b8c3241423d1c02d087e019423e80710e461e4c89c848115361ac42b487118212292c28c46c78d8e019454b829714ce10fc88480750e461e4c7f08a908d8f01941f8847d152e1204016842d0b5e0a5c68080770d361ca43908ce91d6e3ab426585830a2a0fdc2a28a6714aa103c7e54495885e44c41fc445f88223cb20cbcf5917023a92058c45f01621e8c38884950d8e152c2668196a1c7124482a505b80ca2a22828c295225e39d4102858318990d760c4831b10260d744034ed78d3e446a6f8c69d21c51f4e430835d111118ce0c4879c8c4f1a94283409b8cb20ca2032c0651b3a0194019804701360ae4103814081d300ac886406580ca03a43e98a3481d303a409dc035082632da074c0e900ca44cc51540e980ca2704290809b008e01941a083470572023c0e0804701360ae40478ed7083e03a403289ab0c4e315c14e813b02d60a544084627805a18cc3138599145e36cc14b840f213903a64fe8065808e32ec04d80470b42019404d8047006a0ae40a0820d082603a265dc0351a05315e14e90508b4b057c12840e99dae107c15c83fb07f203a46f845a1882632ea128c02d0cf106ae01a8413021d019604d8035008e416c3e982b9011e16840d581a500ca315c105802104a202f431d85a4a277186473a51398ab2115a89bc03508263ba40334167805e059c18d80c6989b05c418d8c4d00ed26264c48987069144d63d58f5ca267112c76b5131803244be15c8e68a25b00cc11845338e8e1ec42994b2382e22c8a6f0c1230ade3782656c62d19592bbe0af817715dd44ae0c18810a253006473440e9808e026c047829d20a238dc1df801901d133ae2d78cea9867155461951278aae304a892c165224705b458a51218722224a88fcf7900e5292e270818088fb05ac0b88a4a816f11f405b80d49b1310c46c44b5d82be05dc5ae511d807e3a9288dc3d3074136ae1328033040e36ac7ea4fdb856e3f6a5cac16b02ee2e5288cc2050e1d01560b8816b15f1002610b800900aa031a591c1771645445e0b085fe9b27364c70b4ca186aa00fc661807d047a328288ac64d0d71435614e85eea05f136c0bf902e9c8f1a846b84aa9831e2aa26dcc1151b72391a6abc031013e355a650c0df0762328279dc6a10a0d37a601b90d481a705e4069410b821637a20ebc1cf03ae3cea889c25305f93e0e22384d703363e0a888c1951e193b1e01880691d8e01b2887c1b70da9442e7fb80d8857f0afc88550b3862a42ca886c16500ed08c618783130461024622581b5012131e62e28c78a2170b0c1a4510982da0594529510785763512882c5631c21440e3668d64a20301cc39187930e421cb421d90d31a96074c3a54d658576359287fcd39003a08aa87ec43b0f261e443ca87230e5a1c746db8d4b03963a9a87dc1a5029943e63c185f2a1ef0c4418982869e9f05dc0af8b4e87bf)))) (q (q (q (ReplayFast.packedGroup 6 0x8da46bce511459178646b85e1007200ec4d489c312ca25c421d8171133636da4d4c5e1135225aa4d6c1a90299002600580089353008c14a80730e421cb446b843b19860a944a18a2c93371c843968cc312bf0a944a1c5bf21ed235e01a8c5e8bc300d419c8337065e0cec87385e11459202618d88d68bc3263c01d802300e61c9438e90ab12fe0ace4ef89c9137a04a612c823a8103151c810405f86720cdc197833b05660b5c02f80810bc226b475f80a712ba250c681803b0072270c13589890252096407e88089287017c2f080811d7e25744d6803d13c61044796895f130d17860408ebf05660a4c18783150bc21e4c39180751e3e34cc039814f1286008c24480da8bc3277c2f0808082970c4c1888e7a810325ac04082a500be0acc1898311055621141498d4521ee26bc2d68423085226a40398f870002052c4cd49a988761ca43918ce90f26174c7f084570d3628942a28af2908b0c4c1888d45147507667b48001219502064d482b305ae21c4144896b0876076462380810e521c8c67a879305ca075422b41d98e5e1cd4396872319ea1e4403a82e503b2115a2f3c44d0456354c04a45e19f6e021619c8337065e0cec4ef84111d7e439a02fc2b313520f3c18985bf06220a1c16b8337065e0f9c02f8845014e02940428cba80bf0acc4d483cf12a20b5c19b832f07ce17942f085e705660b5c42380a700be36ca4caca0f00e9263e144895186260c447bd487186720cdc189831104fe0a142e282d490c7104475241cb90c6074c0e588a690c721c40e78862908b0c44187883d108a0e144244947928e09644d9490d87220e0448647f388361412159c9c9056626a4871896b08761fcc0c681531ffe26544ec840f16f23b844c78cef00e2250c000800319e2055c4a84ee1851225cc4f1829713652de621d87f3132a0a240228eb10006008c01681571ee5276621d87f3031a054c5bc899505123ffc77089d91d62008c0168f739f5e25cc6cd89b893b327644a34b798f263dcc3c849d99dc2366c4ec49958fe6054c03a898f08760634390872d13ba01f24c7c7f3031a054c390872d1e1a3ffc4a347f3931e1fcc0228997029710ec0a5814f00ea1c84391872d0f2601f475d818b16f23f844ca47f3931e011421d831306220a240eb8299133225740a58973029e270c13f802d054a1fcc03841d78876009420890fd2192114c0eb8db6931f265c4c7814b029e42b4390872d18be0c4418a803f1ffe3aec0c5814d09ce289a856c14f1b6e01d414c895c931f263c39090ad0296053c0388075005a0a244b989b2a15b26647b0898d12e60a246a04b7986220c54856498f8e5a10ec188831513ba01f475d818b131d277601e8cba931f263c5bc89dc9a0f341c0a64c4b805e312a883c43b031a352c39687911fc143b61898311220d438e72889c89e3300d41fc414b866e0cec1888315028a3c640a550d1854225ca82dc40f1bed3c7678e87209ffb0c4c18785950471285e0c58ffc932b0c4418a899516f2285a728c31306220a747bd498b853625ca4c0c2a51a8925ce132912c856726a44e489730566416c4bfc41113bd258e62885d48567416c15980391a0600f44afc039061e0c54012848901b2036c07c814f1ca1254e24490b28567277c4a9843501620c447968f451302262c4bf82c5085a12042ae84db0a2e0acc0c0495380ca254c4a1895f128e059421a8abd0a8a15642aa896312a21df426d90a716f542ae189912e92e727244b9899720b6412e0a990ab1b6d257e032895f0162251a4b9c9c92096286c4b984510f26019418990d121c644bc4ae50e38f523d72868c9c92096286c4b984371e8942de162844d0b7218543054973881e25cc82d8411061e0c5401c84891bee036c4f1814f213b36dc89a8726a0b701941898311128e02c44af82c51a8925ce032904b0a9e0c4418a8189028a062c82d87270eaa317c2088972a0b733bc7a1894298bf0ce419b832f0676439a4b9cc5f12e5412e0328311062a3b542708a4f029a062c4c1814f0a9e0ce419b832f067600ac03887270eaa077c07e90e6957b00ac55e4f3f890a308a563c4e7158d3afe0238cba9ac7062c5bc4c23806204748594061807a008202fc05f00c2340a527c4e102950fbe13a8a4f184616bc0328ebf1ac610e4678840f08aa36341f74ebf88723afc5fd8cf1081e0a640cb4efd8f261c8c357c16b1f29189e0b786268abf136c2af85150d5e3bf2585c2990ba929ee14c90d0949f16bc13a8065184610e45858a4f19de4144394872314f233a43c98fb1154a29ec2078f3e961709d461184391d7e2c2c2d7904b20b62c2275fcebf1e85416e4ba8973004a10b426d84810aba408c5bd869b029e34046db82970e522bec6748f54a0972c2c21c85af19de4144394872319d21e4c22a840f17f63cfe21684811e7e408a585d04b1616409c7d8504b99de1c8c3c98fb11805409e3c9872302d636da79fcf3f0cc1308e13a8bf085d7306c2a58c2284eb02c40328a6701620bac13a8299052a2e747108b6885d702c45c44275804a0baa0cbc025213902c6058819700ca09d42078cf1152237dc3c4cf8f152d10fe395807484eb02c40cb843f00ca09d43c4902715222a5c0b68f31085e1e4c71487230b2a01c40168a6ca04f1e248138a971b3e0a545365027887e2a5c6cf8a6d1c13) (ReplayFast.packedGroup 6 0x3dbc39087230e5a1e4c5dd8c6b081e3e7453687971b662adc70e829d1752301c5d84c6b95fe1c0c5e18bbb1a163dba381c70315fd024657f809117861c0e6ab8c6b1776342c015870298d73e745dd409195fe3dbc3918793012231ac5dd425f8e421cb46f2825e98d73e4422a48a18e461e4c2258ab711422eea048c09115fe3dbc390872d026e2f2c25589c1137a103c1fc83fb0cb637d470e8f0f0b1610ac2258ab717762ec46038c5b17520a9463582831c3e0de459c4e1d8b062bfc7b787230f261ca46748721026e2f2c5e485af17762ec47cb83f11ea61fb26fac5bf1bc7171c2cc409195fe3dbc390872d1f22005400c8091156e00d45368cc3054a38dc1408bc90b5a3422048cf6f0e4231540488fbf167215d60c58e0e826f04dc7ba813704ab05c40af82548a1b0eb45b4413797762ec42ba8b39026e2ea47c88c6b1a1601d4038828900060aec2e283ab135e0dbc5e1850d1c39342e7c881e698d712ac207841114da019401a8d9b1b322adc1fc8bc315fe11ac2698f6f00563e643908eb10a8a154c3968b69179a3c3409190c0949f06d429f481b895637f2407c5b90892293a0ccc449220504de22489c1137a342c5b48c6b178604dc1d68199102e15d459c84d3101e16e473c8f0f10363dbc2448afe903716e425587270e461eac3c985051dc238ea407cc6b178604dc6858b69075a0b5c5e482930ff70a8c408457589563a8a0cccd0b16d231ac5e18199075b05840b9825596723ce457f41998956378c2358c6b1786112425581990e4201d44cd829300462f241ff85b91ee239e20cccc6b1786134c09b87fb1a162da42248f91095627044de8c550eda16b421581990b063c3c5e4829300ea1ca46748e03179a159c40c84f70bad066623582d7095626ec4df881b07fe208c6e686490aea0054536826f15fe162479b880f1b7a383c3e08ab704ba09541d681990e2d32c61b78dbc826f0b5c6588c6b178637d4265814f1f2201d439487270e4633a43d58793026e2f247b9869b0a0a175c7bd845517753dee2c1846b0956103c1fb4f73826e31ac5e182d71ee5370e2b38dc29ee72f2415186a5106d04de0a78c6b178601d439187930e421cb46fa84e7167210a422484ab1dc23dc42f4869b026e2eec2a98bcd0d9a1e7c3068ab7054a433a7b8c9c1137a3c3a770cf910c262eec8168bcc9beb11242558d5e9a1731ac6858bc29bc73a8c59c4c6b889231aa6e5cbb10822355e6cd8a6c9aa7293c6d94d0b9776155416b8f9119623de47f74cbb8d760fb442447d585263fbc394872719d21eac6f6841b0fa931466288fee98d712ac6bd4c4795fe2de66cc8a6c949f3c3c73c4a3d82c236da51dc7df17611e5e21c8fb91fc22f1c74a8b68826f058426990610f4e1eb43d58c550e561e5c4cd80750002000c00381371f360dbc0c58bbb14762adc3f38f97179528ee1b782890e5a10ec03f876d054a16b4141447588ea16740c04a2d804a01da2bfc0472071092e125857f0b5128960c68f0c944301d4394872719d21eac6e585d493c712346ab49d98062043c08a901f04ca378a4e6c20720e10c761a680c3063904f60c48185027a03622ddc5bb0b0127163968df4938716bc149869d1a2926be2168f64935b41640b68165164126a6019823506b6099c6bf80b8845f10c4358822e93370584038499982be0a3c03b498d882210d47a2498988ce03bc05e4987807e342a4b7c02d21951e1e3c39024896b01844b584b508760ce419b832f0676439c01f896f0e421cb44c3807e92df00947b88050896b103c6f5805e80c325ac4b7831306220c5421d88a10f261e44391872d00c212d47b4807d054a062c87b827f08520a240a6807502be263225ac03d197612d2030c061130f0a944b8c31306220a6c13f4061807622843c8872d08760c4c18a806100fd25be0168051052e432c4b5494780be00e44a3496582fe046474840d38062034a4aec311062a06940bc814481a70c3c18a811501a5254e226842a91af10ec6614845806231aa420c4e706220c544d6483d8892360241dc2a5213120b612c8c7e8bc316e42188f64856704548594051856601e421d88d700a227342f0883b12ba00fc03f872f0e4620b4699483b91ae20ec4a9898690770acc46b8051139a178403c896f00561cbc3918073105b0a2443845e1854a0aac422405191ae0acc03c85e100be0ce4189833b061e0c544b2882d004201444b889991076204c5278a2102e631ac4c3483b861e0c4441d86390c5e05ec51086bd10820e04350883d07ca28f24b8c8d712ca0c3c188882d10760ce419d82b300f217841898315004201444c589c313c601141f8843b005a25c43908973852a01ca4b8c72d00fe01f4152812f0eda16b487b4965856601e42f0805f06720cec04f8fac905b0acc03c85e106720c4c19d83150042014446b882d06720cdc197833b12a6262418d829b1385254e2f0805f128f04544a9482d91ae017c31c862f06220c3c18a897313860a54416831b070a261c41b83f50d7908de19c832f1ffa08dc150827291af235c4a3495f9e3e01d44b8814f18d5251e18883211379235e72889c905663a84390872d13be257c62d42b391ae25ac2f08313062a3afc010803d145a317c042898f1cd6094c11b82b3128e2712159c411004a01cc392871d056508de189830f0b2a)) (q (ReplayFast.packedGroup 6 0x18226cad119050d363e15d83aa8487090c0104c6f8d1e1b5a5a2c48916891fe612282d48fcb00ec1038daf0536172421185c71b8e142c31f865f047114662268c6e84d31ac428c4263a13601d2033c1231fba09a41318067036606b4079908d0ff1019e7ee8123013e425c1008d9707b2019c3f287f89aaf108c7a4421f8b7e0a0a10cc02900b1001610f800504311dfe314877e992332441814c8f832a06345af4c539e1e3b325bcc5b9089239e2553c5c5135d243e65384c882b31c8c0ac48ff9d0a314c38648fd8d762152469c04116f1234655389ae919f11ac75e48a58a963e62241c4832045227e2df9048912f007c0a6439b80da01a40258ee88713266c0b08e06870f0c3c1ad834887070e1c1c18399072e22921c3c387112e0e6c487438787120e1c44f473b86f21cea40dc425084e1a62293c52711fa234429789048a4f206c467852711a5206e294852b11fd200640d8c8f100224a23ccd0070f323aea69bcebb0f323ec269ac42d0f2d342e12c809082a3063c0a84c478ade311a40dc6c1103503a621880e8846f00ec11b415980560562058c1c9016133b616790fe998b0fc48294cc1890a42f25cdc5551735118626684609503111c540464b816a3c0a18ec64b06390ace01882b281ef012407b49a180be2682500c051140119d63318674842300bc1084cbf8892376a650c42f1e513236347842a99031c8c7504c7784b200947508c4f0e4a002c7fa4c7589ce06d458941e989c200e42468d55191a07a46e44c6b807204642448dc8875b104421e84d702b20eb4390852921f12d3616882d319d90546769854f02a203f45a64c4787c6399a3f6c3f10fd92f362248fa297973924394872308d633a43c98fa697930b3c0da857e978f0f948424bc388262cba5ddc02904b201725d8c79309e23e5a5d4c025220129ee2268a7a96f310d42088c808edf16bc3b78eac96d318ec2cc4b398b5e34da57fc47707f12ade23583f694f733e42e282cf003a10ac04a81431a8929b62238f0a947700d420980669383005c70049bf82e631d46e749bb82ee09424b1c02d00e5228665f880a90c7392c6e740f181e2300a40dcc8f10362006375880090371b8c49348018de225023b0c76100fd02460488bba8ffb01746508ea68abf3b9c397451789c205f428b44ab9c3605b477c87ad00021cac7a043ad80563964660815881d31ac4747409181d229b46cd80e914da12ac6cc80e914da2bfc0488bc71786151c7c884ab010205cc55e846b081e3c6212ac46b0101076664b817f12ca400c85f40e994761e4c3918db701d2057c59c40e994761e4c3918db701d205dc5e140e981d22da451d87930e4636dc0a78da881d3409c51d40919f222eec12a87230f2611540748ba901222adc5dd80651f51057626d84811db902465dd81d90abe29b401f815d178601e407480911f2226ec4df80a1004a0eb403887750e421c94396871d198601f480b8ea68abf07640ae8bc301d22ea40488f910956027c5b4816d0aaa2af46cc8afe83b305745e180e9175202447c884ab17762ec42088a6d013e36645b4905115fd05765dd8dcb09b603a47c889bb137e057457f802b1b3615745bd8a6d029e36dc3918d951761057603c8091095612348178eb2827b00d46d983f90cb6378a09bc4490c22182c366862281d302447c884ab02ba29b45dd803503b22adc04c8b6901d21c8c3c984551fc2103c6628bc281d30574536809103b22adc04c8b69027a2f241498f8701d204dc59c8aff1b1e2f0a0ecc15d14da04f45e48293177600d4255855f03b2103c1fc87fd1e3e04dc57f848d17851ff62af87210e5a433a2afc15d14da04f45e48293177600d47c884ab138226f415282ab179611242e289af1dee2f0c09b87230f26115c22a8553081e2f346d983f90d9a387c2bc861082bb04f45e482931a661c8c3c98a3b177504f62df8bbb176204f459c82550e4e1eac3908c55095627044de855f081e104453680351b6636646cd83f91e1e16442c58aff178611ac23b863f02ba36f426985050a020dbc34d85530d321b2c5e6455f9a16095209ec4e70b7e04f455b844b1cf104f65dd87fd16d212ac2df8bb10abe2bfc27382550e4a1c74390872d1e1a011462d818b054a3aac5e58c0717520a747348283003e0834105837306f2051c09e886314d904f614e85bf138226f401a865706523ba46cd8e1f02791ff65dd8bb104aa1c8c3c980910ffa2f2c4008ab71d2a1f7c53648018e421cb439190c7180e10445d4809f14d91ff62df881a8e07418c6c3455f89ce157c55b844b0b7e12ac215455f80f23ce404880a10956366212ac4ab04aa157c5e18f6f004a311a2afc255004a355a12ac07104aa3dd2286c72d18cd04de03a8fef0a190246255809116f21c0c04884ab004a04dc22588a1156e2eec5d8855f1672266c7588bc316d21e5e246902e8abf2adc79c81d716d104de0128091007212ac24483ff0b0604dc21585ad0b7e37d45e4862d0cba19542af8b391e7231dc5b48bc31e860a6435289628abf12ac21585bf179216b469a8f91138226f43cb8bc30abe29ec5e6479782c2134c4cd87210eda37043fe8385100104de012813717963e444e089bd0996136c2738f0f17862ce45e4899b0b5e1c847be876c8e07024401c84ab1bf1024609b8bcb09562bfc04887031786) (ReplayFast.packedGroup 6 0x121c23b8db3084a3bec1bc88970e751c5e62c8cee89ff00d4209839a876f33543d485530d3a13fc6f642ef876e0bbc0fa8d728173012405c447389ce112c527445b87720edc04a43a981be0ea438b40e188b6038439f84728e031c043b642f386c20bcc1f34ecd8e6e17aa759c4131a31079e0f380748ca319443b64ea79d9e025a629c23d18a50936303824d0c193a3e21785950bd925ce01689729d0b10bc1fc4e67849600826c0c69d0aa63602732c5571e7539661138c949ca30f3c0b58ff2875f0ebc3db4e4b870a222270dcf6b050d382e6188b5b1d3a2c82701c671211936362a98d8d1c05375e26f868b0a39370e26f851c9b4310ec88f4d819e56341a6b1c93712721bc44904d5d9ef23a826a1c5832056146a36fc6df0e0d341e7bc8f3486bb0d748204c77851a31da2f1c6151ecd176e2ed85e3085533168598cd3086202dc732851c946f0ed41db8d44944f082c1638e368cb3196419347e98e2e1fa433b46bf813a1afc0d2801b011d285e20980678aca019a4eec46b201d27361498ead0f9e1f5c396872b18ce000479a49bd82fa13846aa864b0389265e7e8821893170dcc15b8d06928f09144a3827290371394365881b0a7d25fe07a80f692c716fc2178321040e165401d8f6c928f0cc416a47f5852e34ca3d0cb2d1a891e3e22486131b011e3601b89cc8edb0d9465c47698786382a37cc03504863462329c6531ff103d607a86f8863b192418e85890f1a1da2070c0e10209125e070845b0186125c3d081048b3331bc65285ee897b10e4816433b830a0352174c3e51b8509fe3969014846316bc223878e810b272404281ff8462251c25e823100ca3cfc4f4802d03fe26440b084d31ca243b45008a0913a20a5c6a141ff92d23cfc4f4831101a626844e88f410e421cb40ff8f0d142e27c2138c46b19c508c613880650462366c13f896912f227a44e889f102e63dbc39087270e5a1eac786818b1bc2391c508427f813e104c7ee8deb0c7a18bc02885cb137a166414b8db30846065c41982e921ed09c60328231013e048c51d803d08263f746f58d9b0aca21044cb896b04e21c8413f89791ede27a213fc0511ec226f2138c1970e5a09c4028843b137a01f414b818b10660bcc10042718e5a27a44e884d307e2110462d8da10ed908c66cd8311062a017c4d0896912f227a40158f410e421cb40ff89f113a23ac47868d63132107fe39689dd1d7502164e48339066e0cbc19d897f03fe01442e590e7004a08c4138809112c60ae402f809d032e40ec1818a27010a0f9421b8a3719b907fe18983111296009472890ed057209fc5008a09051201cc0ff87f50e42262c4c8831306220ae4143903b13a216b46624d438fda38e2662ccc513e1320e3528e1892ff27e44e4806106720cdc197833b12fe439a4dcc6cd190526ce0f78926931f054c0c6880c931706946eb898186220c5487d48719aba13344f84231857225c20cbc981032e08c414488710c3d26064c78196846339441188091032e258e14b8a008463065c1448313062208c24afc0251a29158622585610362350a3fac09d03ff0fbc4d041979c3607fc0328e4b06720cdc197833b13f202140cb90e6846300ec11844bd931626d20ffc1ff13f112d63fa8d32846308c4176827e83ff07fc70d84b5012107fe25e8e4b00a2172c21c805f1c36260419c8337065e0c4c19d8311062a018420789630e521c843918ce90e5a1e4c7568f970b06151430d896b21ce0f9401f8cc300fa0a940c590f704fe108c21482f707f60fdc0a681ff007212040c344bd9c96386c4af8061081e25ac016803500a20c4c18880730e521c84674872d1d5a160c6d984231a0600f425e82a5050d13c627887ec92bf00d40288061096a103c4af87290e421c8c67487931d5a41ec7cb85830fe226e427887ed1365392e4c08a329c3b429c04b47618556111c3b0450d808a1432422c30f062a211270dc98113f201442e5861e9303052c4b589f913020c4c188831500be351415289df18b61cbc091872300ea3c7c0a78d0f130526064c0805113f126064fc814b1c360c4c188895712d6349401f89810e41386e87689c890e3052c4384a37946e153451349818e5a26026aec311062a132c2698d5d132126064c084bc9beb00947914da18b5a0a9487b4d8d9b1a115a4afc05f061e0c547b0895e98a70ec406f871694bf164462948f394e205cc52648eb809601a243fc8b11c3622ea27ecdf5050513ee1dc83b714bd13e627c84fd09f613dc43f44f991d623cc27c888489fb13f444048c3918622021a2c3451b4121368918af4902f213440b467f885e0ffa295c52b076619fa52fc047011d230e443852b10f11fde2178dcc875f1fdc1d748518dde1b94461484d829e213442848e982be297a27ec8e909fa23ca462c41f084214fa45bc6e9118922ce45988b50dc622da70dc6ef1179381e0af817716b535e614d8d789c03057c0b58b3282ab05bc0aa8b5a95df05c45774df98416013c0a04de3804a434a6edcc1515222e4c56e81d717f5213627e84fb10992af614c86a514410af602782bd011d21563468642902f214440c84f7102d214640f885109f22152123c02b074d090e1238242875b0eb455e4dcb8246104c0364d718d3a35c255ec4111579316662c8eba9aeb3d0c0b68d749b8306545364da99946))) (q (q (ReplayFast.packedGroup 6 0xa02533cec103f126ae2248fb318d210aa3c3c4130d9a2c4c46284e509c63b2232dc413006a2dba2bcc4491ded096e5be825b0af219cc32d47399fb22f3232dc7871b362e4c2bc8413165e2e747c78b9e8af3096c3c380650cb62ac4209813d1b361ce421a809117262e740168f610e421c8c396879318b60a944d58579135a15f47dc8ba1179a2e622bcc4131b32122420f8ce318f215e41278f37193926ae30b8a668cb71e1c209865b04b51ce60488d9b0e722e4c5cf8bb117391ce6209865b9b3600d42178df71d0a36cc235865b08ee162c14e85bf0e7217bc5c9805f13562be44d6863f1ede1a9c3938ba10f563b8239ccb930c32024453387390f25299e21a84570aa62e82409c81f0136204a3a7c0ab031604ca2bec5532079096e5b8857d014a3fe43a78b6d14ce096c01d8d9b08262bc40158af916df122408e8ce300da270411480d895e32e4c2e28af096db15f47fc874f14ce096c2e58d9b08262e4c09e8af1005a0242578c4351a0e3cd46c085450a8e1c845d08b990e5a1e0c55886cd1e1a011462d8a6383160a9465f425b8826366c01a805f173a2e4c2178df71d0a36cc57c846b0102096a4cec6cd197d15f65b88ff9086a1d3c1478a67008e366c2be899d17262be478f8fbd0e42151c62a8a631731267620980470912327467182271a9915f63a78ff9133a299c2098d9b008e00d42e5843517262bc4048802d1d42341c6c087210a8a151c62a8b9917422be47d486cd18ea14f446289891b6615f46574af19b362e4c20985cb027a3fe421a8489193a338c1298f37012200b463f8d07054a151c7bb4a639f5227ba4cecff90e9e017c7fe8a63133a2dcc01a8d9b08261ea47428df716da2dbc235808115e13ff63a78a67173a104c6cd8ff9085e2cbc6d9805f01223a84391879317263ee412d4ff99ffa2dc47fc874f173e299c2098ab1173a301c597872f190332040484bb18b5e00b414b8f611a2a1c843918bb10fd93fe67fc8ffd8e9e299c6cd8b9f0b5e34245c944f18b5e10d46838f351a2a13c43904ff98e9e299c7fe8ff8a00b05845994ffd88262cbc5ce4ff996e200d402f8d9b0826024475087230f262e745c989ab1f7210bc7428b991b6611dc2258a5e9feb062440e45fb8bf60a942bf45358b72011c2268519059e27bc0a18d450496182c3088613078e14d453f4b9797362e5a7f9c02d21453f4630b8c78999f333c7274fa3849618420ccc61703313da61558f68997b32f42eb4f77826e2e624d3c72d1c9d140e26685470a051e1e533874f96fa10d4208878700521d3c3e6c2971e45039e014804107e21e44185879101ce1e0c33390248cdf19bc86e474f973a1e1c5be87cd08221d3c55847cd9fa23e8c5cf8773a16e092c897474fa18e1ce639189728aef2b0c69c425b9356203c5cc419f9f462e7a073c029008210d420883f10f261e443ca872d0f061c7462d8f0d204a17cc02e82410762039c12d87390ee61d3c3e6859f0aee10747c984d3033d1e1e0488fd10ce63f445be87df0f2a1c743c8872d0f0e199c21a8411134e2e7c01290a304ea3ddc5584fed8d9a181a7ecc429162511a626e847b08d13f467e88b709e8f136c7a34fd196fa104401290469f5b367c0484ce582ee33926a8c69d0aa6354422b4fa9831606d47078b329f4709d45be4f9d814220427cdc0b5007200827c8c17920090c362df828686170c2c186870e9e6f09243b54df39ac23fb2657cdf31b6521960cd844502c23aba0e6c65f195d072e0e581d503a207344324a0b8cb6282a690c4d31a41033e2358fa08197033c00180ca82af0114220815700063ac26a4cd491e6d3df61ad82291c5535666ac80a494ff29fc64686da8c9f193c2438fa09ef719ec6bf4f7395322a9c54a4f7182e62952722c1531ab73914512419388823f647868c5b0326356a7b6cd9b17c53dae82182869ecf342c5f24f53881e079a66bc02519ae28b27a8c1ef031112fe012840382da3c0a1d4c671097d0c1e20084030a610bc617b82f0820f0d4c06f8295020e0c1c1d4873c877f0efc1434df9952e1a945484db9877a0c82626c02f189932862148f50908b21146dc49a993523282174c61705d10b1e1638df8968b104c5a244d580561352295c6e50a55258e14f89629353434411b47018c9a1c0233ac30f1351097e012825e84bb097433a4009800200227a4c02b202502b618680ac989b0a546264db9813e36e279dc02b2175328601d8ca09db3104c76c4f37887244e2363c02d0d8d0fbe0e483ee9b570a6c6d544d58532435a221c44309a907e60b7906881a7034c0fc4ca99952182a795c19b16650fae1ac83b507d50bc6178828082fb05f41f58ffb076a418a64dc3c719353ca63468caa9e33024c0f58096990b0ccc6424f11869a030c0704f0b84260242781c1951d5d3be6196859e9dd3197c1944ee7801a085a1d6c1710759362e2258d8a94bf10bc52f474391124484446413d884604f2128c17104a104063a181008c1f0aec3074ee18aa63cea662c119090a05fc6624edd9e2232722c6c31501761632767cecf02e22c82767c17321bd181e126876b0c0d12fe33584be9bdb0a3c5f54c7d872e20fa62cc92512421ba44944a4f867a16a463047a9901e10bc1fd424f849e16a235fc2b90d7d1d8614987610556000463e473f882600d4742842f1db2) (ReplayFast.packedGroup 6 0x1c9c62a87ab08a601442fe8035082615d412d87bf089a28642dc8e851bee39e423589ad099640a450f8b210f523b646188ed316b52866048828d203630d23dfcae315ba3a146fb855502da11ac55185010102132c5bc8ae08aeb104c01a805102762b8c4b68add085e3a146fb8db308d611dc55180811df62b8436984490aca3aac7878aab0aea14fa2fec45300a2024475087270f561c7c21a8a4512b62a4454b844d0b7210bc73c84cb1432103c6fb85fd1ee2096c3df8555152a14044078ab6943302441468e088bfb16e42268e79099610bc38f895b1d421c9c3d58df71ee21efc54a880f0f52362c1fb80150032387c23590990b0214142fe8e3a8f7f4114750445381223a843928d610e4231543948cf519d20a3401684350b96341c7ec8545081e286401a813d08a6096c2aa854f0ab22b746188c39008e1b3463a8b5b03b6233c5908489168a32747d08dc50f7e04da467c8cf006a3e841fc8583118a17440c58cca88a710d4048802d1fb2103c2e58a19027a00d468385451d421c8c3c9872919ea0a34091813b1c062b744b58fb91b022b845738453059a0a9417182e504a60f246df867b09922d14774836c9433024421a85cb1d421c8c3c9871f148a2a447dc8fe1152a096c12bc1b10b8a27bc00e82a315e1030604880c1008a01e46cd80a304ae28645398be708223ff46cd8a730f32096c80681d9167e23fc5824a199b361c7c7508a970e421cb478685e118d2066c888810714c1095e0608d9b0122011421a8f610e421c8c396879300fe0a9412b806f14e5095e04885cb090210b401684351fb2103c2e290b107f1041e806825a818303040838be301223a84390872d1e1a062c21a804500fe0a9414680351436287c2098257186a37dc39f87a91c15095e5f180911d421c8439685c5086a011403f82a50e5233d4146802d0bea172c683825708a630c212bc72d1e1a10d4022807f05520a9c50c8a1d174e095c1e682e6945715646d041078182041c048825517ca00d44e589c9082628ac3d48be69457104c02284350b963d8409e87210e461cb43c1879300fe3c34152818b026e166c20684910b6e40b45f54255806a104c5158be71bee3a1412a8b049457151c2668f610e4e1eac6724a298316377a4d8c1771c8d08862a384351f79041e06089b1086a0244750872117520a340838051006a1cb4786818b008a01fc1528091005a0fc42098a2904421e3c51c87a88f1f16e43c742218826310c09e8563044128a62098c3b145616e46fb873f164a27145af4107886a01140488ea10e421cb403f82a70e521dec3ad8ce917520a340168d071fb21514207810684431b341db41078b9604f421a901b04b61cb4786804500fe0a943c183f1020e112409b83b70b36092c20684911a8a3dfc59641078b9604f4048802d187e041c1108b5f138a2c946cc8489168a107c7d086fb1b8a1842110c5cb01220a8c68f828102ee1a941b7801d04160e8c110831b1649041e51481230b960244029810697530a340168a698aa63682531c36f0d4a21be18d83a2842b37bc41e41078546347c43781770d4a0dbc2eb83a30742085408349c589a607b4055836f1b2926c62a38091005a0a346d0498d988615bc260846b0912020459347df86de08141864767891240c2229c137049640721dbc0450e5a1e0c03f8a631e190b662a984570f2636341db80cf8b06033a073c6a5121103060738a7301ce2a4406080e705b2011421a8fb908ae154c0488a9b152a2a5c75086130d9a112439089c51e2d0b66640879281cf1d9c03c80a30bea039c5f1871f0121039e0128411086a263412d82d901ce114c2a28d850e46147e0bb807081cf26340128411008a10d41f887930f221e5407387230e5a0c2c38e89b10a3d0b660128411086a3f3c3ef8f230f220b647cf40c181821d9c53980c10ece053c0228435052601d439087230e5a1e0c3c9807f1e1a115c152818b1522151421a8fb90aa6267654d8a950b8a2672479c20b20391d9e0a787e08183172c03c80a301821d9c12d88f314e229a40b6829705463e72479c4350526406c548476780f2028c4798a73086a02447b0802d0e42341c39685451e1a062c3b348f38b9601e40518ba914d223cc14b87fa975301e405182930b9629540b887fa974f1e0c02283f10a4a14a40ce90f11df21032060c435082203047a28ba9004a3f6414b8ba68183096c2088435004a024414b80c11ec13f661498f22818333743918fd8802703040094d91899a151c6c88fb8a04b32dc5555021996e2a8a4dcc5791371405e2aa825a9df316c477c501386620c8a803cadd00ca2a42667c045199d400638d8757000a0c5c4b24ffd8bc22f9266fccc119be40027f6c4491fd93fe6272842a9fb315146c247db88961f6a7dac2a50bcd3ea66de8aaa9eef139c8824f1b89961e6a70ec44d090210b426d855d204626bc5bd85c11dca36d44a280151c393b862268d7b885a35ea2fdc44b0bf5116620784589d9312742604ec18b8a3d92732c3cf07a62faa65fc4db089610aa657c6e710b906f61a38341037a425a634cd9b15292e866cd8a989733366c52244838d66120a138c58304e103de24d80f696fb00346254b73889e10aa5b8c4491f6a34b254eca4704ea2a725b7c0171e3526ae224868b13552db60b78e6495f31a8454d4af1859e)) (q (ReplayFast.packedGroup 6 0x62c62d82a500ce4444758804500f2072416b8085086a0fc450f8ddb16b602b439f8c34815b104c6188a1d005a01cc390830b0e461e4c3928d610e5233a42e59139027a30e45e68c371d5a3e5c2c181cf19c602b42448b2080df0304033802d00de087621a901a80df01cc3918793086a01bc8034067852a030410e825b08be0954033802d00e61c843968c5b054a1c8c3c987270f56125454a84fd152e10bc28d8a9b15f2154c25e906115323aac530451b885e431c207913b1cd237dc2c18205189a295227ec02d00e61c843968f0d0316316c1528bb114d22a6439c8a9a892b00b4822807288e30a742f14067805a01cc390872d1e1a062c16b80850826019c6f08073208a29a461f445f805a01cc060821d04b60b5c042845f005a01cc391879304b6030421a904500de29141ef8a9488bf1c9c3d582d7010a019401a841300ce2b842a384cd02ee33942808ae308bb11ac742421d852a08720d5c2d7010a06aa10ec2d7010a096c10e8045005a01cc390872d1e1a062c12a8a91082611740338b5b1c9e30c222eca1f05ae021401a8413013e048c08789c121d6262a10ec02d200e0a547ad421182da1a9431380cf1441075e6ec860a8127027462b912f05720074049808f206e069474b40e58422096c07281d7005a3ac46cd848114c2138410e8a9702122a6c14a8a2a843b12046cd842d005a10d414b8f6121461ca43908723081e33a4396879307ee444478691390b0631a40c58a9b1d5a1df45d040e584220304072821d052a09562088ff2843b366c216805f04b610d45cc895b04ea2e8422682c50c2a178428c8f1718d2138426f84dd0d82153c5308efb043a36d452a40e58182084412d802d1b36120412a8ae3152e09d422f8c41164e0b1401c8e1d1876153c82588d301ca2d8212ac4350422096c7b087230f2644e40608d9b085a01bc5cc8a9b04ea0ae45d0844d0c2e17147e88d5f0f7a092c7378d4484230a5401690a3052a103c2088211018200b403987210e5a095462d82a508b90dd614e837509f9117624091291d09095624084951731084610882951fe50846060840f08220a5401683f100e61c843968255008a3c34678842d1b3615ac8068959152e295453082111d3a3dca12accf1085a2e646cd8481152e29541fc83f702e200542c182631a262a62065c31b02e2032a108c02d00e61c8c3c987251ac21c84185872919d21cac277823120f63e5c265869b0a4a146c0a780ac824b0a3479140c99f2640fa060c0c901822fa404880c9024a02440168211019210d412a825b0bfa2f8a12ac413005a00d410880c9139210d409d89cb17c62afc5d8804504aa2f9c5f2842f1bee3a142b28db3160a11dc0b98f6f1df63abc390872303161cb462a879318b612f41528beb0e7e1a9c40d8cb1167d08460488d9b019204963d18a72815b3adc756907b0d0216142c38125015a0842092c45d08e104460928111182103260488ea10e461e4c390872d0e5233a4146871f005a030421a86051e46301c7cb840f0192366c522895712b6120433085831d5a2a5c77185910b1631a4669854d02122a6a064c28d086a00b4791840f1d421c843968c070e461e4c38f85bb01921dc434c825a8ee301447d8901b1862287c56e8c35089610bc2df8d528d33014401a87230f261c8462a8cb715c625b456e842f1bee16fc74284bd1f7236cc810847715ce2b8477d8f0f0d4e1b2c34c836f06f23ea2064c035051a10d40168f23081e3a8439187931f2e1c843968c070e4a358439487dd19ea33a41f885af17623adc756907b0bee2b7434085830b0a161c09d8fa104b611ac2448fb101922c822ddc435148a2a444ab895b1762406c7dc8a9704b62a5421785bf089639e477b8f0f07f60fdc00a80191c3e426485785ba81930a340168165015a0844064803d03b51816048871f018218145d08c368c0b1c7c54c8ea10e461e4c3908c55086a40b46228605188210bc01a8a33146a104c6cc8e851b662ca42358e7d08ee3bec04086a7187a3c3c365869906de36f41bc8b628c0b10d475087230f2640b4622871f153200d45198a350e421cb4394877b051a00b42e58fd91a0e406c7dc840f0a8a096c61e813d196e2b94022807f1e1a0a940c58771165236645a2841f084219ec7f8860511e60d223b8c5cb02e60a8c53182828bfb15542bac16d2079114e1498c0705561cbc39a872319aa33d403a8395a0f60e5417244518d4a1fcc68443ad9c2641520c7c4d703da1dc46d840c1818210d4048802d031e10b46cd84511392272c55f8a7308a62f9c2f0851917ca138426f84dd167e3bec6da83ad1609114e208802d086a1f32228cd9b090210b401684350e3e0a345cc895b12ae114454b851909be137477d8661081e3c8a228cea10e5233a41468d9b090210b40168d071fb21514207866107f2160c00a85d70d3633e44f78fab03ca029a0c7c091005a114c4e48be313962afc226857517ce10bc2288035082604ec76c8d990f52096c59f8b0517ca063c6904451885e272c4e4843514e610447a2825b0bfa2c1401c84891c5204646e4880f167e2f944cd8cd908a117f60b987e08aeb024401684351ec20a5c39087230f061e4c2ba8a730276406c12d4575886a10440208f451aa239ac66e85f308a2096c5f58f670a8a12440d88f2e88a7024421a8ea10e42) (ReplayFast.packedGroup 6 0x1c8c3c987270f560a642aa8f31081e084207fc0ff00ce181402f40ff80ce017c13282d7018200cc12d81db0ce60a6c7ea8d7701fe160c2cb8653064e0d2c14c86af04c6241c3908a310e5a064c62d8241047a23622f1cd9b186e366c281cc310e7230e20edc05f00ca2a8c67787230f26017c0328053086a3f8408d405f83b6019c2fd81150bc6017c7b6805f0db6030414c807513961c843968f0d0316316c15287270f561ca467485fb1392076c2e580670d4a140c83d8be517d212246cc85650f0e11246718423168a188c65446db80ce076c38f814f0db617ea38fc0c100be0a642fd81db086a2afc7a98d3a8bf7096c02f81db01821abc14c87270f56104c6788be30aaa084202fc1db00ce017c0a785fb0db704542784675885a3a8a2fdc05f09b305ac12d405f8bf6030414981db00a6019c21a812100ea103c39087230e5a1e4c22b8545023a017c84f811b08a6316c78682a50316136461b8d99091217144f3841f19c640c4596858f049e184226cc11d09b243840bf870103f9046e5cc8adc80bf076c0608293086a048420780750e461e4c22b854500ce017c08e8e030cb6366424480a50846046c67145fb83b610d406082932036096c08a80670cea178e0a784f188261224687874b19c608a45b741db83b60f366cd8ece83b7076c1e6825b09e22c1421a804500563abc0c589cb139203040338d9b17c608842be8be517d615943c383a717d113c61e6825b03b604ec55f43cd83b6366c5f181db086a15547bc82a99ede2c120edc0c1052601d4390872d03b63c340c58453086a1c8c3c984570a8a019c15484f08633124c2fd42a9808a030414980750e420fc4015830b0e5a3c340c58c5b054e0aa41528453086a1c8c3c984570a8a1ca43bd80671b3619d450d8a1d186e279c1b7833b0bc62e9c18c83cd073919d62dd80c08bf71cb4786818b18b60a94022843507e219d42fd87b30d9a1a6621483b68bf700ac2fd8b5e8ceb00ac5b285fb8b8a27122ddc29300ea1c9c3d5872919d216ec22844f19306261459484f1205a3ee459587871649178e0338a1f186e30c43c38c3889e3366c59041db818210d414980750e461e4c22b872118aa1ca46748121081e019c019867503b617ec8128d9b0056030421a84570a8a0a4c0338123213e380c4b58add044213c48168e0f15c22b942f18ae68bf7030421a84570a8a0a4c2fd842d09c21fc40bd8d428bf7030409d802b052610d456e822109e240b45708ae509262b9a0edc29300ea1c8c3c984570242103c019825b0aaa44e47d88d9b0bf60a4c03a87230f263ec42aa802b0a8a1c946b0872118aa1ca467a8ce918722b746188b5b008e076c75e88cf08d61b346718c370b06098a2fdcc3915ba30c463a81b509ce17ec61b4675a042096c6cd855516410cee34f8744836f0a9468e41218526079a060cd9b0e3e04840328ae3008a28bc34c806704ca01440198413091204747ee8c9d19c62dbc12d804b0092165c2c7833b1ad634dc1a48c3b036e030433a469982420194033871f00661a646cd8b228d3301440338b27145e2b8c01580710e421c8c39690c718b6103c1528daf0fca14362118afe8243366c38f850d0d3230d40bb871f0912338c6cc8423023a28bc5f3840f02420144033811b15c6301c397828f1c85046e0238d1902361e3472c46998e3e1a640bb8c348d331c7c21a86db17cd143638f8121086a1d9c2078be7186a2c9c8288f6f04b61c8428686988ecf1c7c59187499a462c9a36dc28f03cd0e6e04f865a82431d2429181208587099404f811500da103c80f89d91b2e0b0c36d82fa82431d246cd81210e3e0e6c5ae876717290e6e090871f1645048638f8be71b36048438f828f00ea1c843968c5b054a0e6c03380330b8a32542098489023a338c72c822d1db90e6e14780750e421c8c3c9872d18b60a94022807900a2019c019843507e230d45178b27205a081c2e289e70056310c4e2841316c202e41b9826707360294091856f092636fc61d867b21522632090c71f17ce04843a4c71f188104866cd80510e3e019c0908b9502ee1d22090c28f00a2019c21a80750e461e4c61a8a2f15c604847f0825a8e97122408e80d68e932b7c51181208e3f2f0c03346db8512079a354c28f10211a063548ed08ceb3f2c67142e583163ed417240ed80ca011c019820720e6353401080ed13d514b633a82388a4b2cbc2568e0c8a4719cc03343d987b21d2c3c8872d0f063c34296880a87b3149429183d88c0b104c6f541038b8a040a068c207007610bc2ca8e0d12c60a7c1908e29090e0de406885f104720c9c6238e148bc7062c3c345bd8aca1b4c71145bb84e24252127cf37049e3aca081c44d0205058e26981628a3716f47fc44fd885e2dfa09cc24b09a604e401043d991423c32117c4310b72185415d829d1cea38dc2f1822f0caa092c10683d8892b06947454377813e0dda22fc56f1f1109a62b4826887b30aec6c789ab1b51073e04e81ce86ef185415d829d1a72363c180824b07b20f9463c860908921a4c36d42d38496182a12ac1231475087636586a7178d073e68d8d1305a60b4422681a5003a183a072c2b9053a16fc3a44093853a024a060c3772185019e033809080df160c6714067852a0394033821d00dd02b6334840c80df00b403987210e5a0394060806f1e1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5ee877315a9034600980d1182904a621785b90b2a3834190829f0bda17c434686131c2903462178129008a01e416b85b900260344048828d1d421c8439287270e5a1c743d58c5b1e1a084458c8d991bee2a242078bba8423062c1528091005a004c4fc89fd085e16e41f88173138a2d4c755873f183a028c13780611c8e30a4309882a81a301e416b8b2f1cae2f0c2078b191512028c79680d11711076e14085ed040a3bba094c12905ae16e400983f103b6103c2178df7165e30544fe8ad513f22c64048844d047a08440158f6f15120184390872500821c7410c80fd17120b3c4e28b53022e38f473141db8252004c56a823d151201040ed8e6d012108f601a841309fa3a1423b842f0b72113428c8ebf1f66181c3488f0f1e0213b2108c44d0b720a2416782d31c6d079e21785348253184c0098129081e305456a8c2903b602441468ea10e521c9c67a875503ce0844544822187a23f8a108c44d092a353c69d8b5303161f8c58c41db8026397456a41298c26004c60a8ad51852076c048828f1d421ca4392872719ea1c743aa81e7027604a454441db889a16e473c84cb1cae383458c846b02e6076c7b741e785ae2e240b6855707aa0b940f041db8e4e1a848744145816a0082090c0350b2a258c14f820706420dcc296411b885e2de4407857909c6421a08bcf01085503060548d6a80c3018454440679cca420c5b540619a162f7202fc33d0ed63182009c05f00260094208843505323c8a009c05100ce004c03080b704b605ac06040b782fe046401d842d091a02dc2b586031b46375c285406180c2079c009406180c230d2009c05f00c210440338117002605c43a4401380ce165402f802500821044033803b086a0fc47e787e108aa3c8c12987930f2a0a2411a871d040a004a08bcb211b3e2c9a060c7e100bd0186060805f80be019c0308df11522046c08b805f0241046e0338673028a046c08b805f1532114c5394145828a019c02f8061022e103c5398489052615047f385830e5233a484a41458236045c02f843514aa29cc01582211ede0a4c5348d07152a1c848288a9b0a8a0c6412d411b80ce017c0308df11522046c08b81219f1e2a6208dc0670ce6019c02f806102362a4408b840f165e00ec21a8a4514e61224149854107f237e480d8583084205dc6c8825b1b1a2a543d78a9a8237019c339811700be046c3c2879314aa2a440b9802b086a15f4110805f08ae41442a2825b148a2a5416781b1213200f44ce411b8e46046c0158f6f1e6a29c208dca4d05260c9c03a411780ce01842078b2f0479018602f812121020514033805f03b636d4246811700f2046c030843507e21e4c3c8872d0f06316c786880b054a062c2488207053636bc2e484270b5a10a420e8e7307b2371c2a1895483b7048402f908103b6019c02f81451b3e2a5a0a2c11700f2046c030805f00ce08443c881450e5a1e0c62d880b054a1244103829b1b5e172421485c712b61f9423f8e728423048402f9080828b05140edc7930e4609ec1a5414583b608447db41218a46046e7db81450236045c02f87930f221c8c3968f0d0316048413d8a4d1aaa332452c427b85323c7a090c1170f221cb4786818b0f261c8c0a2811b00be10d4090827b1aaa3324530427b9492403423e41458586046e08d8117008a017c0a28f6914e5051602f8a9882373edc08d811700f2019c01d805f0f261e44391872d0f06316c7868683054a062c2cd839b1f2a05ac0a2825b1bbe3e447d7827a8737045c3c8872d18b60a943c987230236017c03385c5192a0a247ca8f1f064d079e72b806683b7017c0338e57152d046e7db8051022e017c03387930f221c8c396878318b63c3434182a50316166c0f381db02363c7c0a283271bbe3e4413dc4210d2e09ec274850b08fe371c74f432782ee294a108c1170f221cb462d82a50f261c8c02f806704223dbc64c8a928423045c3c8872d18b60a9402f80671932295a08bc05f148a0c9c02f90810f261c8c108811700ce3674357825a8697017c52a43278a46045a108c2110587019c6cf823d80be2a5a108c1172142019c02f87230422291c3398d9d153908468038067085e16547b7805f1c52295208bcce1022d076e11e81da822f019c01d805f07e208447ca814f05323c7c161816b04b6045c245848d1b6a36940e1856b0232163c3018cd2822f051408b8a42828b29840b088e8822f053c72d84cb0fb2069405a814512ba081c1b98f9b009e013408b907912c10b0e02f847d149205dc8068a528423017c033821102360b0c0bb817102be2a4c52b81e914c10b0e033805f023608f478f8e5702ee367c529423d8b2a00ec14482071cae16fc720411b80ea01c4015811a8423017c03381e784b633bc6a0811b8236395c0edc28f14e9046e1478a4c8027004c02d40ff88ce1272060c1770fc1017e033805f04ca03040a780ff02d6096c04f8115203201b41f98fd481ff0f34060c06701fe017c060839b04b5030607f811b0182017c21a81db00ea1c84391872d0f26316c7869111054a062c10885af03cd084689c901b0bc5079e03a872919d2079c2e8840f0b0612247d041db853203020c9cfdb1afe3e6a08dc0ff00be0b5c04280c100ca019c132843512da0a6408d807504b61ca44f182c319d22b7483e8ae482370194029811b0d5e) (ReplayFast.packedGroup 6 0x125a1a2c343068917c64b887e4838f02ec0e3414597f22d0c2ff8ac4825305842f840c38252030a06bcac301ae05140c240ff89823e2c07f80d88cbf05dc70c462b8c5618d435c461586423ca424a461383623772304c25b16ed04a66cf81288c0f194c1af81151b7d180e1ee83e3024636fa2fdc547180517c60b88aea8bdb05dc5e8438b924e22a41c5891888cf119c07a455997e2154c5fd44b18962383207ac0f5093905460a885590bda449c5c3453785ca2aa455742eb926e14dc49c415182a20bac5c745ed8aa215245c245598ab22e6c2a68b908bc7216442e86e310b5178649d89390dce24822e8c6371c2d171e01983e71ae6397a2dcc847195e216a29bc6e3127514d629a8846871b0e3441f453590b21bac42e452d90b6216437888468a4726b47fa4385923224441c2892685b722a444182db11290f1e1e38a7e8a3f22cc42888b711810f0e1e88920838f0f0c7d98373218503ce07981c70a6e093228cc90d122a0df448e4495840e0a7c11c43c3878e0f0c306447182ee05c458a445989d6051a1cdc3831126392c44543778d9a159c385422f927624dc375892082a330cc5cb412598062d1c0a88b0c8187030c24a411b970201da083cad50bfe3072061c0c3012103460ca816b0735030e08d80d114fa030c21885cb00a20344092840f19e2278458684810bc2198460185910b16334c28c8ac9007e23fc38b8107168d049606180d106ee10dc014822f024a2f521bbc0c301a20dda117c5cb00a208ba061c0c301210b0e1f2904c83cf3bec3fb40c3818603445fd40c383ce1dcc06880c30586154c1678470858711342e5805101a216e44f08bd5180610bc73c8ea1101e132c3918e290f262c347cc846b08b20fda061c11b03ce1dcc16180d10a8e10dc0168bd5085e0964750828d0e5233743ad840f1bee2c34040846b07ee160c63b80c300090b0e0688a7c83cf046c06881e705ae028c5fd80d1023629f41618ac91d421c84396843b1752330c152847198061e3c60742c395923a8439187930a8e10dc81682590e421cb416b901504b609bc607856f1051079e0688bfb023603440f3847117aa034453e8b4718062b2451e87210e5a10ec66182a50b721854161447181a22fec068802d08e22d1c51e81610e4217fc564447194b60e2451f41e783ce03442178eab1805079e0688bd501a2079c5fd4403807e100a0f3c0d1099a151c21b802d085e0a5466e840f1bee2c344df869b08e1046e0f3811a89d31d4c3a887470e5a2b3a085c10b069105160188144897f0a5466e44b98ab2153c604411b823612560688bf0823712e408d80d115922f54048825b005a0a3475083cf02d612545158727054a303c3aa878f180606542a781e08973172c028861505760a746c7866f1cd2092c63c86090f961a4c2028efa892b00b47508a2b0e42303c3968fbb031606340ca8b471f8e300a245cad508fb30745a9819b2171114e0c58fba886b05dc81e441d852a0a3c5d143778bc2300a066c31b02e2033208dcd9b01a2046c5f8424f9afe051208dc0d117f6172c02883770246104c27e85650b22162c1278e0302350dde0688377006a10bc2098d991d0a11ac2298435083902060408b0c886b3a8439387ab086a300a229cbd301022c0221ac547099a05dc280441d95f602045d74405806a104c23b8e8481ef06b407b402f805e05cc1e643d9885e0ca432f859110450f3618d8251189a37cc3924243848609b2108c6eb117d033677380cc821700c408540d184220b5c042822f01a10e6e2a89066864f00b40158afc8007333c2ff80031c710b960ca8f2a842308446cd80d08423004c5ee801315120c9c0538211051a083c06884310b72096413788251eca0104009848107360b94694871b0e462cc451642e5808210c4009840f0cc227f44fc8b89163230742c5859119a6076c172439b890210c46788dcd081e160c2f28d290e361c8c3ab8a2d000a053c18b8fab09723a42193c01315120104108828d005a0344009856b05a64034193840f17761c6c3918a2d133205c457643278026120421885b907520fdc2c585911eca10c44fc8c1d16a62c6466988ff05cb146456a42d38ad610c44b2817f02320b4c242830f0c06368c7308dcc85a715ac870896502321214358890e847b25f44bc863e84233eb406841b383661b52068c01301a230520edc02b02ca38cc75d40d181a2004c1088045010a076c11e8e5705ca0e6c30a8327079a00b416943cd94d62cdc5dc802510c90e6e72b8a6f00c22cf482d906e85cb395c1cd83cd0c2a16e4009905b05ca1c844b98a6b004a147a1e6c42f1d56395c022844100260f340168c1d08062e221e6ca6b16ce12fc5dc439b9cae10bc71480850882004c4e38a6f00c23c0482d80250eea3bb4202434b93363d045994327885e38a42dc84491f66181c369831988f23bea11ececb03b70844022801307e2076c58c802b1ede1c84392872d18aa316c152831916a5076e0688211047a389c30a842f0b72004c7558327069605cc7b787210e4e1cb43d58c5b054a024460e82951c8e30a41f2829d2226076a1a5c01316310c9e022844100260c9c5c4871718390c9e57e884d15ea2c5c0168f02863302ac6de87df0e250b963968e831e1a109451442d396a6219460e42c38892182c1258e86847b004c5ee421181a2)) (q (ReplayFast.packedGroup 6 0x33aa059c047082600d41fc8423083e02cc16785e70c16092c85a8e668167011c209803507f2107c67185831b360d3419685a1193a04743a580d506b609b419e824501663562196cc15184e0cb41bec17310990d366718293008e104c2c1814f069a327412982630cde2e321a6c14f184e0cb61498ead0fae1cac1938076864b009474c430582e20f3217ecc5b1d02103216ac53703061d0440642a182c2000a00bc01f002d097615188da847f05dc2dd42118e263072021c2930b5e0aac22389cd0ec2319c5408c0714da3fac2fc823f0ae6010c1d9832c820f018c6af40578d7a0f5c6d3402380461b840618057020e09743618211194a367c6cd826f00c223e2108c0c30dc20e2c21782110dae1a4457942138dd2239438088f4820f030c011825d0d860e2c2a48c1480af015c01182130dce1b0c15085511712008c1098d9f01224034016829516a6057c03b87210126041a150c0c30dc232946cf8091052a0a7448242138426097601186e684231b844a086f30dde24a4208893e80af015c16b8085004627f4108405780ae084e3618023085e1b84061838b0a9227b44d48bb7052a084a02bc0c30046283416b808500ae0846240842f1e66415a02bc0230186306428c84cd0ee20a845df802d0cbd008e10880c30dc2015c6528023085e09742b88d9b07da029c29a8ca70f1e17941c6425d8422030c3708057194a1d9c361837e8423030c2a6838b0d861b8401182110e8a0fb41e18b748423030c2a6838b0d861b14332885300261b8402b8ca500460b546cd86e104220bf449b822f0b1607ac0fa8c871266235443a88ef01be2fa4518825d15310b56061854d0046015c3708ca50026214c1c586c30d8a199431582fd01320b540098437083a1dd217ec6e1042224dc11781eb03ea321464388d510ea169c47780df06ae24d411f85a314620cb217cc4051df613f2108c4b1196623bc3098be880af030c2a680570d860e2c01180130dc2030c108842f0dc2030c19242eb8dc20e2c38f86c10cb20baa108c3ed0ae2366c05386e10a5a1abc2dc40578186153401180570ee20a24292878680af1b8438f83ed085e1b8449c838b0e3e214c37186c103d624dc29786510eda12a42c883f680470d342a6842f0dc2030c01186c3071615c42928057194a144c45f82112006245c1cb82128423030c3708ca5085e0844109c29d0e1508461c9892880af1b84292842f0186015c36e8e2f18de0eec19885e91c560e1412d40578dc210bc061894100ae2174257880080470d3421b854d0b96014437080c30026008c65282130ae2142428985251b360be425b821120060bf440e8c7d10650bf606180a113ca1acc2178e75225e315c638858b003e215404484588423136410842f9885e32cc38083050f1e02842f285db01160bf2109c54d10a6084c1be822f05ea0be448088ef090238348018f0b12250df6380892107a6096a109c54d10a61a6c2e580510dc20df411782f505f2240430a88ef2006244c1098bc5072e36421bec62b195a19ac653864d0e0218fc48989210d1a0df448d402381860d3421b854d085e1b8425385710a4a008c2cc84b785121dd2011c54d086e129c0118801085e178c257c2f52069008e24085cb00a210bc335878f096e162c2c883f919a6008c28e814f2079129e370838b0e3e1b0417583650ee617aa208c6510eda164482b434d8ece1b0c2a6834c860b10bc6598701060a17943c7438f8b2a38aa02bcca7097612bc25b84a700ae245c43b892d125624c420886471e210e2e3708738869b1b8406186b9069a32941bfc85d0ad607dc49481f1117e1b841c7837f122e3ca448f434d81861ae4009842f0dc20c962928057069a1b7471783bb0dae0cc42968629064a07c41c5434d90ba07dc40040578d5e329c25d84af096e1e3c253891710ee24b44958737126223e402b834c8d731b8437c86b90ee51e3e25784b707ed1c7e370871e8f0f10dc2a680c30eeb004c22b87930e4601cc0168bb48ee71b8442982f50e3f1c7c2f04771885e40d23b3c0c30eaf004c60645eb8eda2bdc2c885ea8ea7111c77a46f98dc21be449d83c9194a1b246b18ecd05f91d2663786d70d2210aa1c2c3d307091d161f68e6512411cee861801f0bfd1ce649d83bb194a1c7e3578d628e27004c60145298a5236c2385c59912151be649d83bb12411bc60098ba28dcf030c613465f8d42197a35ccca512751a264b98c7313611966327876c8c2b383474786891c2914be49d88d50a5e24ba117c22f18b21bd4376893e85ab1b9c06186b906420a7c64c83bd0ff20b5419986150b2a3bc230ac3210d1a19643f786148cb30c84346829f0fde19641194615806e1852375ce19082a15f2373c59514950e36419838d108d146660c85491841084645d821111510e2e28c838a8db730a436ac013181d1ae614f86b88da732646dc87f88d7316542f546af8dba1b5c1988629197112c62588b2e88cf12642334129825205c4584469390a62164374885c8d0311345a6433b85220cea10ec6190439184e6858a9882fb05e40be45ff8c6e17fa233c44b0c25005e00b846689e3047427845bd89ca16f226fc4df0d011a0e3388a0a868b0ce41a244838862120a327c4130c9d19068578fd284bb190412e466f851e39422ffc6310e7504de0618136892f012c37c434d869a) (ReplayFast.packedGroup 6 0x16bc14c86a503ba2c0c0158d0083bb0a645e783f11d2a2aec79c8b3d09a610fc11841ad828e053c0798081051e3a540ee8c26828f03cc0408e95028e16b421182c9051e08f46e78729035a33a45098c2a847b3a5409185650a42072411e406f80de2732080c8b10202219a0a3c0f30102159409185210392051c5ef8be102ee091c5ef829900a62c0c15984f105450b260798be117be091c6cc8b02828f03cc040856502463a5429081c9051e05dc11e8dcf0e5206b43bd8c2b028e1a940d48d87196a0dbc845423d82ee0a3c02982b3054613c458e81dd80ea06b6390872d0e5233a483f8ad7180e2fca0a3cdcf0e421cb40158bf515b22d5c1f88045035903ce0a3808101e6051c6cd8c1a81e717142248e950d9a124c41e824d059a07743be8f4703161264079862f0c7218f44e88a01010a3cfc4b4823d052605c41d941dd89261b342b28c1717b227a45f68ad11e9e0d7c14988c503160eca0d9c441076d06b67a589c4828f17140ee80bf09de020422485651d2a051c0c384931efe2fdc56d8ded092211046e780450e421cb43c182fc828f077405f84ef08e2104c01a808108923a540a3815b054a06b45fb8adb1bda218a0d6c44902b60b3416485c50aca1b340d98421118a38440c580f3061e0c44317863913a225a435e8383076503ce0d6856516e211240798d050cf60dda0d9c5c51fda0fea0a3c5650246139c0d48493028e06cc65a8d6f16dd0d7e2b28b710d9a26e41f190d90691077604085651d2a077458d8b03163e2c1c55082930d9a124c2208aed02c2171403a83b70e410ace4478861020304042ad41dd810203de07b80310aca2dc422481230b8a104c6cc8489168a108415981b306be0d240ee8dbf0492182a1afc03106be0da476e415b8b8a056c68f414592ea048457d4081802e1b6c209813b024615bc70180c3089e00d42098e8508d613f42c8858b085e36642028d9b0b960f3402880131db218fc74681290d4e17bc14480750e4205140408c02879b27e4061844f085e366427e85910b16101476c863f1d1a1a9c2f7828909150f0e3698e708777151c21a4003851e000a1d9cf1d00e9001e0b6854f086e406c81e8d910b9a001a1c9c39717b9005e00b8393072f004c5ea4393802e2f721c6c4cd0532152c073406380262f442f68062871733d43ee872d00850e161498f1e86ff322c3908cc886fb004c5644367946e171a0e2cc890c9641d40e2434d88d60c1219ec6bb10b50cb626484c708c603d218ec547099a039a0e1c56f03850b562228262838705e40fd40178386005c150c013181505660ac879284c7009420140c980262fea003c00701910496009812484c3024418d8b208387005c0e1821104b63bf47d841c38422005c0e18013052610dc09d82611aba115c68387930f22000401587230e5a01d40a7826315662bec727848920622cd2131cd9b002613c411f8b0884c3366c009854717f5070e00b81c30026029c108843704c2096c54184b9004a341a130c293002610dc12d854f2036341c42980250ad229e212ec26f1055071e3c987231fd1070e00b8211038609bc00982a3052235f446d41c38076071c8068d3f081e097405b817f0385097621b84550f261c8c14982299a66292403a41c780262fec0bb80638d4a364202fc2a31c59005e612805f002e071c11482910422018c547894b016e2944015817100ee1ca4674856d1296253c2168481201a137c7aa8a5d0a1616bc74e84dd151a3f0c520406398520a44240856d1a4a1ca4674842d007625142c185d71d5a1a6c28a8063184d08a61088017038e30545448bf11a4a1c9c3d587210f061ca467484cd041e10f402087ed202216b42d8822902ee425422885830c9211ac2c485410f82103c3e287a5081108a60208d250e4e1eac392871d0e521dec67a8ce9004a0a4c10782e300b20a9468e836f02ee1a9484a83a3063a11420e3c01700c209bc149825c81cf05dc2c98ce481af18b45b440178522366c00b848908e2366c23580750e4e1eac2288c14802f338c2c18413006a0fe4211841f00be048c6cd8211002e308c81880d70cb6163c2788f4f03e20a441d48b4501fe08a43038a4f04c6309a06bd031082600d4091813b1b360a4c06b856f168a3fdc07f40d797ee306c56d82a116b1005e6718583082600d41fc8423083e017c09d80d70b1e165c0918c2913fa15bc26084c9002e30a44fc8ad50cf60a4c10389cd08fa03d40108c27038e35fa06bcce31b360a4c60a82a31926039a02fcbf100be084406b8293085a029c5c48a89004a349402087290e421c94674872d0e3a405456a8261163238a42c18ead14f6309a130c0fd1d4a01642078d3f00c1035e5c48c15151201a60b6909c80bf017c6cd8211091211ac0348c14816713340b6854b1c9101a62668b89114a2c6202fcd9b082600d41088ce307f2107c21084230166029406b805f1f660c1c30582d51a0601a41b38261226d0b56052801b009601240e282d518460474763838701b10b5616a8189028d0c1e3b58f3711d50916022871681af160c6cd84130f6a1e0442587ff10ae0a4c60a84cd0ede2e345fa830715b102ce2098ce31b36084402380b301ae03b42c1824481af327408e822901ad091612284cd065a2e3458e82930a961a944df432d85220df41314245970a2c5460c829302ca))) (q (q (ReplayFast.packedGroup 6 0x303c601821d0631058e01284390775051e7b78b0c800f001c3ab40f58532039a003c0f5043e096c0ba800704b6405c012816d028e004c1128f430e4e1eac0b18b46844b303c63a8c02843f073c3ab4215857244bc00e808e81eb0df43ab80f502eb004c10f40f58ce603d4009803f087608540488f61052e1c843968cc300fa0a940c58175063a300a10ac013004a069e0488c0f052e29a20bac6170429051e2a9869d0dd503d607a8175034e155421d80250ae903d63ab80f5007e10ec009825b220e0094131816d1d5e15f40c58b4718063f1c60740f5828e2b94009825b202e2a7c0128f4302da00e439387ab0ce62acc14b86a501ea189c5108f4508d63e920a3cae5017e02842778673012206243528146834f069c5cf421f8186302a0d3c0c3173905d657280c315c5051e107831b02ea204a09dc673012103fe14e821e81ef062c6e940f58d4a34c2074c697085502e60da804904f215fa031c207064200cc1bc80b90b1a099c738404989ce1c0a021c5d70ba6160c20d8bb307f900be09d8d9b0092018c07480430c3e03d4217803508262f0c27e83f90b0611ac0098bd1160200bc5d140f580c6010c765861e81d3010c30f842f006a104c5e184fd1b320fe45d283270b060d3458140639b3601240218121018603a4031849301ee2bbc0098bd717a203d459d40f781d22f645ef8471167a03d62698299028d018e021812101d2018c5ec8bdf17b611c414c84cd028d03a62b781230826380c01a8043032e366424480f7168a107c2108ce320621bec0748ff71efa181c2788ff1029e03d4031c01317ae018c5e940f597b22f7c14c8b51028d039e684841b01cd01be35287290e4e33a43d587f31425012e01583048093104c0918043024215bc7018d9b006a065c024804b002603d40618bc309fa3a146fb82f9083a0f642ef85d90bba01bc07f86cb034d03fe061844f01fd01be009806e834f15bc7f481770e5233d40d38707094214f40f28742834f048c2b78e03079233f430140ff882637dc5e183d905f2366c76c8aef030e0e6c34b8e7881eb012c0098c0b047e0b22074c4891b32104c09180350e9603fc0f288c48097366c20980350096030c5e184fd1d0a37dc2c1846b08e208f2025c043032e048407480498826048c2b78e031b3600d412a90eb01ee012c0248d051ad2080c0c381a9034e3dec19640e99b36010c090861f01ea0894238828f01d23072112cd9b0086048407a8471051e366c60a84cd184a051e03a87270f561ca46748451028e339207ac413024615bc7018035032e36642448b45083e108467190310df619ec07a8ff1118a36fc0f28f7d0e9503d62448ce3082613046cc8423168a00d407f8ff7045a08942e880f4859b0ca47fb832306b218a436f4291863605c406341dd854230920d6c55318110406149810100e501be562801317fe01bc5d641218c46030c31041018e520e2c39040e995aa04045f84081851e2652021c043072e2f74021c13b03ba06b404080430026259c090404383ba02040d680c30086366c00980e883bb02045e18043035a366c0098bfb175202420d6c1ad02762b520d6cd9b0359071e147802b02e231ea0d6c081178602043738ecb17e2301c3978723064e3a840388bb702e62bf2074cab3158a2b342a981dc80df0a344b7840f00dd0206074808117cd03a66cd804301d2020409d801315962ff421d81c7205903a661280819b36010c074813b0102004c5e88ab90aa610ec22b87930e4617b47ca40e997ba020602180810522104c00980af05b22fea040c08101d2010a040c043035a1b8435d869f07a202044938ccd09e106b66cd82cd035a1bc409d8043059a06b414b802d00262ae45348bd0859b06b45ee42c980260ace6cd8bfa835b0a4c0218d9b0dc21a7c15181ac83bb10e46ae41ad8d762422079c1730d3a373c79d8727083643a2074c6e10d76436a040c6bb08e2216c4d988bc808703a436a808101d2010c2e58051082610bc01a83fb0b163a142b381231c06387c36586a70e0a1c2433d84a107ba35fc29e81eb147501be1558ea118fe1c84129872d00d600f4633404381e603a415080e900de02040098e951b36010c11f8ac48087366c0098043047e3002021c5650826366c009823f1612275c4ed83850e521c8467a87dd0e5a010c5ff86cd0b8a3fb441e8db3054a114c462414788d613dc6b68ce2822b004c58640f7822a00c42098489168a196c4e0910a80df01bc079c39701d101be0748013181603cc0748013010234d474a80f709122b140378bfe81e703a411f82a081d32f74079808103ba053c0d684db01d2051a0d6c1dd035a02020eec0f3010207740618e95006a2f0c27e84130b063a14235823d847a0c9c14780770e421cb41598c07156a0c1455042b3864e2c1c1828baa847b0c9c5df83051639077676580f2835b3d3c79c8470828f057c0b88b591e722c7a080c6cd0ace11041d9807503161c8434c87b281e72f740a380f30202366c60b410181023a546138565024614840e480af15aa16bc1478101029e01d4394872119ea1f7439685f7180e273c0214101855616bc147810102e200ac78f889511223404394827919ea4294451410180a604040af81ad180e2c1c5a08eb917d906b6155828f0e5e1cd466a8cf50729051e0798081028e053c0d68be117be) (ReplayFast.packedGroup 6 0x6640d3427f80260acc00241458c9e19f208acd9b000901460028d9b00a10326149811480a303243ab8145000a00bc13f8013000a39fc00285cb00a2278412ac29d006a16fc32b84fd05f206ac15b8374828b09fc12d842f000a004c12a82d31b320512169c439005a17f212ac25b08724142087c09f006a048c20982551c0643ac09e810f1b2e0adc1df877884ff1d5c7c782a0844b1a942e741159fde1c8c3c9855508ae105420b8114828f1b8400b4115800a00d47f7816d179500160028146800f14fc29e84e305a5001600280071a4a1c9438e87210e5a1ca467a802505260b5c08a80a300262b2486588d70556103c60685c505b234fc4d7809104fe089412d42d9800e001469287210e5a04540098ac91f1a062c46b82ab181a0a4c0128da10a8a277c4f087230f261c9438e872919ea0b5c0518bfb0ab23ee480b8c0f180608942db86cd0f66024424c88c505a713941164115800e004c00282d70b960a4c01282d3022a120458682d9180610dc791840f1a7e1984151826f1a160244744880885b31204216844b09b615748118b7b0e2a1a6c0a785ad1a010b4e00280070026349439187930e4a1c743948cf5004a0a4c4ef89e117f636047dc8c0f1806158c22582d318ea1b345a384d302c20b642de81b11c4616dc462842909c608b468582e3054a184484c8015007a013c02e876b1c690b6600280071a4a1c8c3c987270f561ca467480250526004c16b8609014e405c2fe90291032105c235818300723e9a169c013000a00941d38c0c8593005484c422584b23f8c1e48029087600fc6a589971b41001600980048253125471f8e70800b29f415080c30026303409480070026367c6858225081e33c40488b0d1d420a3424087290cc21d6c2c1831b0009089609480071b3e10e400982d7083a37d2094c0c3002630340948b2f081e001c21c82c8825304a400380c901861e0404880130bf63572094c0c300263034003812905560b4a094c0131592001c06482d704de342c06180130252029c80b825d044a20a2094c44b0f36138c273842f0a36030c028800705ae06c42b290971e1e19047148e9f0252061c70f863f1106188435684f917f5097616b8d0b04b90b4e416809085930a3c6fa41fb8e46349206ac56b02fe325c242811903b200dc06a81fb1892007c1dc82768503006c01e8ec31a79071e1e881c684f30a7c1908c991ce2125451383bd070d099e7e2860e847b17246bc864305f5056630f801682771ac43884125806e326424a831f0f19047e218811e822b34cc39187930e5233a46788db5081e160c7af4007872e001c0a3400b80163132078c17f03d20a7411e4007822a03c400980c3000e073c12d812517fa3b84602904b04c62d22092c007022a03c40e7825b019210b4770813b02b2049412d413b80263444009813b0a9e300a09dccf1081e009413c40f18026045400380f104ce096c56480130186302c140813b04ff004c699872104fe300a140c43b0026136c2ae8b7b029e36dc7ff872303161e4c3be9139181d099e0788add0186099c61a813b852e04ea133c43b1a661c843968d4b0316235c15287230f262e4c80a91390a0503c6064837d0026030c0788289053240345a482bb0b8a0a044d7801f00323014849826681e310ec69987210e5a352c806842d00263b040784263885a05662708fc2823f1ac430c811e82870f247eb4115800e098c0648013028605646068d9f04b6004c0128085059204540b28d4913c214cc60742c988720094042859d19e2103c00980911806153c25f415984b6004c606801307de302a0a1c42d013a050c3ab8d9d201a12042b5809d03b20a840ac840f0591056600986c7154a2bec0ac8b34828715ac240900d042a315c74b81430a290b2615c842d0cc20fe43bf80150032318c04784271c36368a13cc29919b9098e003826301920df413c80130592367c60542c98026136c2ae848116f6053c6db87210e5a235c1528c0b012239a41648019081e3a12164c025052a432a13cc013181a16bc012842d0902408c34d82991a29098e00380c90026098c5648713007e09e469b825a84f3004c042900d04f22d2c38688ff0e5e2c4439180b71ec22ed213cc02504f234fc2078f5884f340340098b470e1a1cbc3918f610121098e0098ac90026032401f871304c6096c38b8799081e33c4586426791fe2c3a131c0131816403400982d3168e23fc586423f8b161644240842f07523d8c77d423d8b7e10bc24680db003e385c6c98dc2845b00ec2858dc7093e0fea003c007072d08962b18620843f00ec64c8595053e081c4a38234800f001c0a3c01314f9047e2df90d481b700e43fb811f071e036a003c147000d03a634a80e8843b18d46fd41ad841a0a020b3c29d0b7e00ec2ca8c991d1e0bb46d64147810a051c01283a7002610e40d6825b1e863d143948725081e1d6c6b08c0b085e2cbc6fb8091161a03f414a816701960034235900f189506b6009802508720f7c1508177012618641dd81ad2079051e0a38163804a0e9a0a3c14708723d142078f430026302c6fb821e828f096c009808502c608741508147043f10bc00984390e421c8c3968793097a27846078ac9161a186466189a9054a024489d8e690b060814626421d802600e408c84891b920a843fb8b47147a1c8c3c984bd13c2)) (q (ReplayFast.packedGroup 6 0x7540e88189004a2af402d803909123e92082c001088a05b427780c305ae0214082850906be0a641c68fef08461ca4393824d0ef61d541a681919dae17340fc4105882600d40298001088a05b427780c305ae021406785750b2e151c1c68423049a1aec27c83d30d4217f41b1818b032202fc24480b5023a012467180d906de0c5c7be83eb073e239c439877706aa1cb40828c5b18a61cf2067c16d09de0a643528fef07661ca4393818b0ef61eac024836f0742075406742718aae1a74784827114410f5606184b90532139c0248b1307a91116000867509610f56257836f0bf506660cc881e849b09347bb438d882600d46fe83f90af23bfa1b1c4ef03121aec40f85fd07a6062c45580491a7a0ed466d836316dd091607e83d51ae900061db8211048a030c0ca800102aa380406181dd038b11141bf8d0d077d0556244803900f204342ce8195088a0e34070cd0d065100061228d9b038a03840aa800081c3366c06183e30972055c28440019b36014c0ca80bf0c0e152c25585e90e421d443d3834b03be0784749800106a61a8c07045e98e5a445c2f44607832a0f5c26b85ff06f907161228d99084212246718413023a00e403c80b5038a03640a78f7d193a01b400e803d014a3aec3978723206601d2122c3b7048a08421c6c2d5071a1462122c195088a0914303845700ab01546864607832a11140b287171a1a180e022838a848b09142288d9b080605cc06184df082600d47b787290e4e33a43d582990d4a010a122c5310422030c1c684d9048a1422298cd9b09610386070853086770cec1528d468bff3c3439787471d62054c66345fd94ce3c322fdc16b1dad0436624810d1379093624d824c8bf305b480243af875e146a2e1c3ed00ce20ba2dcc60906fa1f541a644d18432380475744cf80f211046c143e181860772069c1790232027c42280d31ba240c21e1ccd10ed106660cc86ba86b709bc002882084870d6c12142bf8a0e141428d84d1099e1eea079c29301e5093636686170892183412682bf07c219ec83b41d7808a110439687831e1a316c0c582a503ad086664785b882370a3408d821886ef01e41e142e98d3e1a9425742ad85d2185c1f283770c9a124c0128e070d7a04542e184e50e422f343d9872d055917de017831c8bdf00bc24645ed8b8a06cc39041ed805602ac0f68dff0e1d17ae4c78a608bd33c341de40578d16015a2e0c4230b86170423f83fe85eb240c17a89228bcf009475840cf957a033c31343c3807616541e145e385560a3c25a45db82ca169a2ecce450811174e02a86788ba304fc3cd45cf81ae0ffa2e6c18b06de0122127c265006e0a6c103810b1fb641b412745c98b7e3bdc63285c6845b19c4116425d80a6097202bc03b00ad033614a80cc8b8f0a7c44f40238a42008a2dec6390bfd082e1058e9a88cf138c233434586660d12066c02b019916ee4a1873e822f10bc08b4239994a1b5c3488514846b08d471f8238843f17d410f87888b233c1c7c1448f8b22123c3fb4101863a0c642cc81010a310dc6312837085cb062c6aa82e48b730b9424a42b5807e1fd41088409134e1c82148c29504a21ca4392875b1ac2032e06589dd16fa08f60168290822b0a6403b410b840e0a6c8368115056e0ad40854115840e0a6c11e4061822a14ea002c00500c10c9e002832680cf001403345b7800a2d422d3c0051099168e00288708b3b00148324599800a25222cbc0051405164e0028c2a8b1f0014613458d800a27e22c4c00513f515fe002894e8afb00144c94575800a28122b9c00513d915b600289f08ab700144e94559800a27422aac0051719154e0028a108a9f00144bc454d800a28222a3c00513fd14fe002899e8a6f00144d14535800a2c62297c005142914b60028a0c8a4b00144fa451d800a269228dc0050ab514660028a8a8a2700145de4509800a2fca281c005183d13e60028c2c89bf00145c544d9800a2c6a25fc00517bd12f60028be0897700145ec44b9800a305a25bc00513d112c60028c14895f001460d44a7800a304a24ac005170d12360028a86891700144bd447d800a2c5a238c005163911660028b1488af00145284455800a2c7a229c00512f911460028af4887f00144bb443b800a2c0a21cc005184110de0028a8c886b001460c441d800a30ba20ac00517b510460028b6a881300145a94405800a2e3a201c00517090f8e0028b5487bf00145ab43dd800a2cda1ecc00513210f5e0028b4e879b00145ac43bf800a29721dec00516810eee0028b3c8773001454443b7800a2e221d4c00513ed0e6e00289fc872f00145fa4395800a2fba1c7c005160d0e2e0028a76870f00145d54383800a2fc21bec00517d90dd60028bce86bf00144ea434d800a2fda194c00515090c8e0028a8e863f0014532431d800a29ba18cc00512990c160028bb885fb00145d242f9800a2f0216cc00514d50b4e0028b66856700145db42a1800a2bf2142c005177d09fe00289b4834f00144db4175800a2b5208acc9b0a7103261428e25004101460c68eae802709940198fd505363b7c6bb4005800a05d40284005800a004c08a81a701922fea003c8c5000d069e00981a684b717144d78bfa834f069c5ea4005800a069c017825a834f014406182a1002600140328ac900260a6413f80510ce60c740488c03005a) (ReplayFast.packedGroup 6 0x3cc16b80850056043c2a28c8281c300ac08085f5019e0b5c04285190aea027c50b812301e6104c0d5850321d604f428980e107c63a7415b9008820300042c740e388d6012a067c02f020210da063c59304ea1422058c495087202c41ca40a9816a430c1b78379073a11fc3e4405f84b200a438e875904362eea02bce0d0b2a00ec14f8207046a00dc092804d04f1000606181dd0152030c000807901c6033c2b2815d0532015c2448119018e102425886a507720414051800500bd041614c8d330e521dec3908025007e381c15d83830b8a0fc41d981b3165a35141028ac30e1e0c5c09683a2818f033c0008299015205742b280c3077234cc3908673070617143968c5b03660a948474057853202a40718e070002033c0ae8565018601e40c382290e521c84392877b18aa358402b83270962102435284d3018e00fc0a182ad05761aec40281ed0a69015e0548001019e057414c82290e4e1eac3908c550e5a038c0c38e070aca11240618079020a12c435284d30a0a11ac0c8803f0b8a19cc05188170d76015c36688c50366062c6b3838e832304140548001019e057414c822901c61c8462a84b10e5a115c6de85c507160dbc0db8c5a8287028c3fd40c785b2115c18d80ab1c1e0e94063818b0285057601781ff142d055e7be80d8820b02a420440f38c0a00ba071caa7019f02a4204837f042102a606181dd000204142b284491efe12442738493019e403463585f501e602a40718721024217140eb838281e700bc2fb83290b320c6422b838b06460a4c1c28441008a03cc79d872108de11b42d885b30e5a1e0c3c5807f081a1f1c153859e820b030c0ee80790002033c8068c6b0186041405481570ade057420b8d0882bb01e401780e30e4e1eac392871d0e421cb4394877b19d2009401f80a30186330c6a582a503160a647678d1f0d4a34242eb836f0836160c1d08505079211ac10080f91bc6016420785410009055e01780a30242005c34e833c820b0004067802f0771038e69282a8819f030c0ee80cf089200042b28f7f0922403408284b1007e124c14c8d330e521c8467487830e5a0b5c2fa83830db6110462d8f0d081a1a741d8824105621d7c0718cbc820b033c2248001035215942738543032206ac1dc40cf8186033c0ee40e1a01a12e42ba82d7010a027c6e581a31bc21a2427c40cf8ce60a6400080e10ade0f9430b90cd019e31ac05483b9007e133c1938073096a1ca439087270e561dec39687ab00fa0ec40958211070616241d48535012240440b984610b6216cc352831b20160e8c2378370819f0b5c042809f019d03863398001201a31ac19384b11d9e045439387ab0db635c410840cf9b96068c3bc40a980024034258407b831a17fa000c3b70186038428480e1019e02a400081050526055c3ea8fef0e421cb462a86db0b8a1b34224838b077a06347e6807b06de0a947d18d4482af038412d8000820b0384082837481c3033c05480c300021124220815d07c606340a981571af603820aec0cf015204140ae82930bb105761dd85e70639033e1db80c303ba033c00084e701520414061844502da0e4c3ea86db1626062c1c580af1a19033e1db80c303ba033c0b684ef0002139c0828079014a030c0ae82930766062c589806707da1aec47d415d819e05b427784410002139c054810500f20294061831d1a1a062c5898beb0d3a019c65d40cf8186033c0ae84b8819f033c00080a90b8a26bc1948d250e521c843bd872d03323c320aec6750001033e08280010cea12ea054c10500f2029406180010826366c067815d0c120df41ba8509077a16e4149818d0ac63484099838f0152047432d8b45092e3934036415d819e366c2098001006a041403c80a501860fc4022815d09be100c2088b330526058426980750e4217143968c5b054a07b4228848919c60c1c09b415d819e366c08280c3000205740ab83e307761f5414983cd1fde158c36685ec82bb12e425d83d702ba0a4c6ad40cf87060edc02284410a620004273810500f20294061816d03aa07e40678513005a0a34757818b16260a8c2e141f983aa14c40b68045088200042738105018612fc17e802d1ec20a5c757872703161eac589827117d50756298816d0882366c0828079014a030c000865b03aa033c26c8cef040e1c840c4872d079e0a041b38814819f14c40008413019d075608283928333062c1ea419189ce443a082c3b70002030c03c81051c020644277818503aa07e428484ef030a380405080c30d4a06620fcc509077a0a640c68d2102660e3c054811d1a1d075600081051c0207540c8c0c303220a6403a872104b61cb4512840883ab055c204419187c612e46cd85190bce14220aec14f02a60f5c216815c820b030c0ea8509000211140b684ef05323fbc39487270ef61d540c88001020a19c47bb852e820b111400082991fde1ca467486a5020a05b427782d7010a01e40fc818900721b6c12685ad218a17020fcc0a1018606620eac07900020414050844502da13bc27380c30882075428c8f431a1a1ca4393818b0ef61eac0248b1306de1aec27c855707a61a845b68d7510920e8440f846b01f20fac144857703110756022807900020414050844502da13bc27380c305321a947f783b30e521c940c5877b0e3a0124589836f0d763b5c1d0881f0646)))) (q (q (q (ReplayFast.packedGroup 6 0x1e403a83410ae614941af827709a601fc03d852f1bc2147203ac12b00020b5c042824f013e0614278406d9a5e36ba000cd9b00f200bc05280010016028c228843b0bb60e3c603872f0e4611647a08075064e0a4c018cbc309b10006000800b00f200bc05284710b4200c408e84130912006c036815719c5028e08e80310cb616842098489003601b412180d880ab009401f800b0e361cbc3fe40038006002c03c8211019e0354056870d0e5e1c8c06880a301e201540ec8ea108750156056821100f20344051819b019e01540df835a81e303441088003015a1c343978723019e00944cc82fc81a3084400180ad0e1a1ccc3aa872f0e4603540678055001601e407882a119be33241698513023e034417c40f18422000c056870d0e5e1c8c2d240db852a057c51640d580aa10241088003004a0e2425840cf842201540018101088e033c056819b1c0e3432067c00b0a6a01e401d8faf00aa000c012803f0202111c05b84d0815b102402ac0550421028605a8e69091e08340964055800604042238079014202b402a848505ca04344c380370e5e1c8c68689731ee9015605080ad00060404223800b08a2065402a40ad820217d40058079015a14d2065c00b0a6902b62b5817b09c202d42428ed51aaa37a44b280d521c2192c8498d891aae07ac7fb80a315a600641788686814312c400182d5076e002c0018177004a01c439387ab136202846358454814301e4005800305aa040422381771a1a062c01280710e421cb46f287270f5626c40508e77033a133405681790a6902b61f2802500e21c9438e872b088e34340c5803f00160b0c07c811900b2122c21f8351100608c426c861911510286051843b08222fac08c81c280ff26c42a485908007002c22b848900fe0c7c001831d18be15fc24681010bea01e405080b502aa036c2df829d091e10bc6368b72814301fc18f816b091a065403c80a100060c740808447077e06fc2f581c509ae13a40c2851901a2047c191407f80060c740058457091a31ac1df837f19161464390816701e20b644dd83288007000c03c82d70146002c22b810101aa0ca403f87210e5a301c1c5407f85ae01e4750821f05b1000e0058457091a040418f8dc10e5e1c8c00185191f0e05541df4003820212342fa80790716113c03f83bf02a6000a03fc5bf18be002c22b857f0912045c3fb407d99d22c2a031c5af044901462418e8c808b199c056401199320c8410382a5056e0dbc03f8c5b026200f41c5835f077a00cc0318020801f199c334840d0ab5002e065801100162f0c1dc400b801e0114065860300220e1c27e85830015003e067844701960044007802b00fa0b4c16c81a702ca01446cd83dd05663d04757872103161cb403f82a50b7501f600783b7019e111c0658011085e003c01580bf02ca014403e8d9b09020efc27085d302120a5418d87290646076c3bd83d3091a3bcc1d2407d819e032c03e80e388260ee2028c1650056014203ec0110b7e0594223842f001e00ac05f81890ba60a5418d82910e521c843bd872d18aa3814633807d00fe062c0e882a5073a0dbc07f8f6b0775033e0658011000210dc27e8bc3082600d42c1828501c63a12065c001001e00ac01f80cb019e03ec0b280fd020a0a1425e8259023504160658393001e032c07d80fd019e00fc0158c670e621c74685805881f700042aa841101c3111c2f140cf8196004400083768197003c1db855f0002163c007807900a6028400884471986352c152818b0196111c6a582d7010a014c2df829d02ce39a4105801f0032083417f8657076e40543a9818b000201e406780e10ae604b41eb40e1885e120481185dd0cfd033e0c5800100f21494096821881970b5c042800f00f2014c0508011000200ac0b98f6f0e421c943938c550e3a1d540b385bf053a39a407f820b003e0064106836f05fe195c6de8619019614740968b32819739a41068019053a13bc16b8085007e03f488e8059081e094c74282fb0792078c2a2855702a2425c1e681051c3d00460ee80010b1e091c0ee800f09620edc6cd842d04f61c946b0871d0e521d6c14c80110772024407e911d081e032a008cd9b1a7e103c88e83b8801f00042c78125054a033c15583a9073616241c9812303ba09ec007825f0122103c01d8daf0a1a17c2007c0cf0246077413d87270f561c946b087290ef61d6c674872b0b5e04942c483a9055e072401580bf052e04bc095900d1d9e12c426a86a506360e942ea83a30b0e1614070846d06e21a141188011001e085c07d823c825f048c0ee8297088e033c13d87210e5a352c394877b02e20ad420483830fda134c09784b1085a1204811869b10dd048e09282ab07260e6c0428447054a0004067803f005601e42df829d01fe39a4091836f003e081400c820d0e42195c3968c551a96062c0968171081202ac6dd84190e1d04b608284eb1c3e18fc3cd8eb5089d04960678101088e330c3978723024a09ec0ee41258186163c067844719861cbc39181239ede12c42408e0d04a20242087c89706190416314863506f21cea079c6290b79033e1dc802f019e030c03c80f302ba113c04f8123082643ac6e58d9b09fa0b5c042829d04aa39a43cd86311c060bb482f856f0fdd038680582be819f00ac08085f5019e03841dc8d9b0962057410884cd02e6) (ReplayFast.packedGroup 6 0x2b62d7869d21de34043e784f30fd902962a4804b0421028e2f780210919012e225807880670f1404a402180ca01e2006c3b9001a1204006848900f2011c02581c9015a2ba40198021040e0b1c0a082cb073644da010c04b015a00cc03c8065001a00841448207046a16541478299097d008603c8065072605ac02580ad01661c9c3d5802117860034235807900ca072407684b116da0562010c16b01661ca467a83cf0392062402580ad004200cc0068079008e019444681cd014a028c1f98232816701dc7f7802b08b100861e78079009602b400681c9089600cc5748047082611dc10380b9004202f419a833f068e06e40898ea705c236fa056c00d08d601e403281c90542069c13f82fd056605a41e780ad03120a3c6e780b30e520c1467a844b006a104c23b80a3111a0a8c52f84fc8147112c0238065014a01ac17780a31ae50296225825306c20b7c05283e6815b01e403282fd079e0acc150816904fe069c0e48189102a1aa403c84fb05e613fa054c44d05720d146318095003a099a025c3b91b3612c41dc800d0912012a052c2a50145012e0b783b9001a11ac03c8065041e072414a818913763ba402582a311120c6c21d806f09b1012e006846b09fa160c0258534814706ec04b409f8ade06942e289ef0fce254c026804f06e604fc848400180020682045c00112d500c61028eeb1585004e0458810801b01e4009800d1c1a027c6cd803500ca00bc02380ed040e0b3c8398bc91a3e00841bd8637006202f2016c1730b4d004e01a807900ca366c20983f90842338c0068e0d005e00c403c8065005e06240238035040e00842098ebf0b06187c258802d0176148c0098dc706f203cc0438148802714b42ba80130a3900b6258807900ca00bc2fc8047040e008430f8189131222b445787b5117210041c1400d813e366c01a8531001a338c20983f91d0a107c210877f014600b404840a380f2019430f802f02b21b840a885710d6a0baa016c0791d7e011c032802d036a1f6c2a182a5140e049c7598253014331fc1c9402d881201e4032802f005a0d2c39084d300fb07741c187ed0b1d0036209807900ca00bc1db8091005a030c01a83fd01ae160c03c90730316011c29885c5059e11340b68f410e4e1d5400685210a96077c07c8eb301423cdc308400d80f2011c0168f410e423154839818b0b8a0b3c01a8065001a10540518139026d003603c9073031601f41468079008e04cc690800d189e094c64e8534814701e40328415036a0eea050c03508263a1404f8d9b1d9201e4032802f0ae21bf40a3409f813e0d0c19a807900ca011c089826d1d65027e03c8ebf008e0194706809f0c3e104c0898eb30142130426281450dc2158c00b409f813e01e40dc9072814303ac0778347067e0cd401a83fd044636fa04fce0d00f2019401780ec80ff10b43588f3280fb08440da840880f300040ba405f80ca13bc1dc81c900be388414e80bf01fa05a403c8189070e0c6c14a87d280f3030c0e4807880f70f7c13a83bc80bf0ee403e8535018600e46fb84890cfe103c2c1805f00f60e4a02fcd0b076e0f3c048828b00be1d94173407d80fa395c229407d853e254402b407b870601e613a858e80eb0fbc2c7406d892a0fbc21c406389ee11bc1d183a507960dc202ac001156100fe0008ae08063081c02384f11f360612008c42b1942002c29c400f8b960b5c0e484ef0d760fb473288fa8017139464640039a5e06b431f400180220004001800b019611e400783290afe317c21884850061003e03680790022032c0008003001e15742188797090a145c0de82d7010a11e4018d0230d5600fa007c4b10017002c29a800f006100fe24481e6801f0044080844700ea01547a187210e5a330c1528c9900f20404008803f00da003c03a80551e861c84396844719860a94204802502da3abc0c58063010a17d403d81a7014101ee0808447007e009403a805502da3abc0c58011001e3d0c20487250e3a1ca43bd8063010a0a542448039091e37dc3fb840f0b16016c07c81d1073602a203ac00f0002000c79c840880ab14fc29b802500220404223817700e21c8c02a400f8202111c012899b0e423154184803f02c23abc0c687830e4600440078055a0b60152036c063072500460ee8001077204040008003002216bc06580250aba121426d842d1b6a2dec8118583029e1a6c038807d0e51018e0708100802312c4008803180020ee2008c1dd004a0e9c0804001820200440008090802314c40658ecb03ba00b41d34001801614d400580011b3601b4008803104ca37ac04f82d7010a05dc031857d0215018e0698179206218c4335866d08be12b470a851f0a5d00c622c83d70ae6034a008c06d1b360004005801108b20f5c2b982d7010a0a6c1038030802301b400082d7010a002c14d82070022114428e8b33006341b40c9401180023f542c18207053601b4008906d00262f0c16b80850aea064c1f1401385323144031401182da00047ea85831b36111c16b808500a6002c1c78013031236ac018872f1e1a00440e584d90a8a2af2018ccd500c600c2036c00b0a6a00047ea829b006609946bb865d040e04ac16b808500f241b403a847900f6093c697806d013e082c1e182b712fe0d2203dc001053604ac10386311c2e108c6cc40758002081c09580331b36)) (q (ReplayFast.packedGroup 6 0x1e41318068819701a427084810211017e02f80c680db12c402f83b680d301e403283b900da032c0698c7501ae0edc25880690421035e03680cb07c2034a06ac23b0705032e03c82d7010a02740d283e50ade0af486682011e7a0b0406583010606025401d8227083e0ffc25983fa81a7034c1db807583ba01d403c40d380f2067c02f80d180f210d413a837c80db01e430b861900da0004067c19f00ea031a036c6190c2e033c63580c700f21674032806d0771033e03c861700ca0ee476780cf01a201b60368025022a1c9c3d580d3074e3d742aa40d380f2100c1f7843481a301e430b809d034a0f942b78201096201e403283b901a213340b1843881a301e40d28079013a0af416b808500ca0ee401283a7190614b4009905d1e79033e30c81dc819b0d7c13a852c818f031c03c40cb80f2019416083db1921022e0da8095058a022a064cee300f102fe03c80010c6502f67e18078817706d42258dd481670a4c79240a582e20cec0e34029a0260b32000c079017602948798e95077202cc000844b005213943478e79004a0e4c0ee858f13861b6a050c5af1a2d00a605280b321e6119c2b28e9507720004782866d014206c422586d91a560f1400a801d050e108c673822d000a00a41fd849f07fd00a624884230af61a0c52f802907f102ee059866d0002029422584b109b61c5434786d91a56005421684db08961c54050800108ce120481180510d6e0ffa059c00121e604848798e950176001405940bb8aca388c27281b10a7a119c46280a1045902ce2b081b10aca388c272847321e63a5400081c90a4209bc46588ef11f202bc47b8cab11c202cc28d83af0f72238c3f58f15069e0cc457b88f481671ba488a88f4815f1b942958fc10a35028600080a51d2a06c41978337067218e40cb808510821b6416b856118be154c25b85650b462314059826b04fe096447788f90dda0fa447240018b1a02ec05084a10936128c87980af0362159c84b86e1014a3a540e48521000a09bc05f82a52132013c2d58d050002146c46488f111da21ac1d8866306ae090406f83a90fd100063dc87b70fd61d3405e80010656037c33b886c817b21a446388cd06a619da000c3b10001028605090f3017602bc0d88567212e029474a844b000a02f4210842f1fe20ee40648111099103262488029881e00a41c140bd815e43cc74a8005014202ec23384910362159c84b80a5089602f452f83b907ee103c06484bd050a39541cb40c987060eb411d40bd800a124405e840f07060ee4014c041012200a402e871b0e321c8c3c18f61080e164a05ec4c907ee03e42c183b9012231dc1c940a1a1e602ec24d80af0362159c84b8e95089612a433d8005017a3fc421083f9002a20ec05040bd8896304205dc0bd0362159c29e86d1089614ec27280a519ce425c06490991d4e007402780bb0cf6131c2d583f30b02387a064c2a5017f3a5487980af000a02860508090817b06c42b3853d0da2112c84b8110815f02f405780a5090e118c0d88567212e112c2c680070d961b441168dc70c7e108c10490af0b560ccc75340bd815e12440d88567212e029474a844b1c1a119c87983b90b1a001c3658dc70a82103c0ee83830b1e41543c281fb072502be0d88567212e112c7bf8f4d0a76108426584e509c602bc059850a81773cf467b40b3814a3a5422583b90a9a0f6425b8559004a266c39087ed0b922802057c0af0362159c7a68e95089614ec27284cb1efe11ac1dc8e070962009414780770e4e1eac28286a50b8e0772057c1b10ace3d348798e95077211ac225853b099610847bf84bb077600940b080710e4e1eac28286a50b9212fa052c0bb01660b3c81d8cff003a1f447678e950772030c14481b10b8a006c790844b014a139c67981f10a76124409b859b004a01dc3908783072600f4057840d07050296052814b03621f9c83c844b165a159400340a58186029205dc2cf017610843d7842f1e723c84225812102b502ee2258d5f085233fc0278f211c521dac16781368173048487288bc8167052c0d88565212e119c26d89f3085a02cc30082c88167112c26d848111a22ab432a8944814b3c8412b4093859e17143cf8ca31a3902363c2840a81172b1c782847280b3120411f83f680ab0b3c67c8095003a01347e28f85038100ce36c81bb006500fe18983111cf6022a017c0fd1ae9004e025802f002600fc2a580548027012c009802f014a11340598158805f004c02580a5084e01e4226802f02b243d4048404587e200a42d78c5c805f01e401784ef084a381c72d8ece805f00841dc802900f21134009804b00e21c8410884cd00f90086010802e8027012c10880130a960eda009c04b04220e0c04983930186163c049802f0772010426680790a8a0a3c0bb8d330e423154022801300b20226048905b1cd901662138037053e081c64c808d01921022009c28f1a661c9438e872919ea05dc02084ef030e0164048829f0026326202cc02504b23f8c02c83c901f207f40448202808b024c01783b9051e34cc39090110b6a0fc42218079084a04ac4c08e5b08660ee4020828f1a661c843c1804507e20094185872b00f20e6c29a84610172015c04840b9851e34cc3928d610e521dec3ad817704b20c6c03180cc812701e4061804b014a02cc04986190db502ce058854b033d) (ReplayFast.packedGroup 6 0x37e14780aa81bb001476740cb81da08da038c0cd00e1028e00080a2818302d41d540bb816a279a05cc0050a6902de00284d88167001423e40ad800a11c2049c00508b102260028454810b0014228407d800a0e3a03cc0050a9d01ce000808b166501ae023806a80db014c69f80a704b900ce00684de8017002c019405f8c8a1b2404640438116012c077827d011900de1dc804701e100c608280fe800b00141c14007801a0eda002c007012200141db800d01560964018800700a6029c04a80a900d900c60558007000a0edc03c800c800f00141db800d00a6029c003803101be36d408e876b020500c60038005076e00346da8ea90b0602ac2c780b303b9001e00283b7001a014c0538025000e02ac72b8489017612c47a087290e4233a42c781dd00fa2ce427a884e800f02ac00283b7001a009403480730e4e1eac3908c550186014c05380df03ba12c43ea86db000e3d741084007800a12241cd858d019a0edc07d86cd0ac61024003818b01e603047c04005800a395c0ee8031000a395c01083b9004a000404286e1023e31ac70380370532045402f87290e421c9c3528ce90f061eac6808043082e103c7ab859b0205021600280011cae02140638093015600841dc8025051e077402f80e7015a163a042c0c7002d017e01884b0807300844af83b88063001401c80b6800b00140f48db50062172c66090e103b2021403b821d1dc900e618a830f07e900c60028cf11b6a05fc01881a704fe144c06e8e60806336d401c8031091e162c1cd8cc4806333c42078db50b0600841dc804101960964146900117750016055802107720014012800109120464635805f00f20774692829301221ca4390875b00fa00c4054804880f30104044405580aa01e2019c03300f1000e00180b8813f027c03c4123831e01e2090ccbf00f1024e0498078823f000c0ac405780ae01e208ec26300f1005e0018016823733cc03c41179e3201e2088c68100f10016001800480cf000c0334103820601e2086cc1100f1042e0018c84820b116c03c41018006188207fc0031ae503ee63a807881f3398c03c40f79f7e01e2079cedb00f103c667c807881df2b1c03c40ed95d201e2075cd2b00f103960018ac081c338c403c40df85a201e206dc79f00f103663ce807881a71f9c03c40d180063332053c003014d033e1158078812f025c03c404f809e01e2026c04d00f1033622680788197000c25f40c78006048205dc0030c3d02d616780788163000c1f640af80060fa2055c003072502a600182a2813b0b2c03c4099800609ca023c04700f10256001826e811f026403c408d812a01e2045c1b500f1021e0d280788107020c03c4085835e01e203bc08700f101d6001861c80e33f7c03c406d851a2092034cfe500f1019603c82890fa101263e88078808b221c440885f110a21e40e980ae800701e402481cf008a01a403c806507720e0c1f8804100f2083c036800308120124000821109ae01941dc802500e214d405580e480e301e4107806d0092000c204809d03b212c403887210b4901c603c80030812315462b80f7042901b603c80030812012404e817100d9011603c8069041e01240008781013a000c03283b90b1e07742048211070616bc14b84d707e201147a4806d82c214d40ec84b080d3024403c8d9d0091017e2db84a709ae0f5a024c3b70092000c20440498092030c02f858e809301d403c815300ca0ee401280710e423154034813506de01e422680030152012417b8d8e80d301dc108405f80f217d402f80d107de031c03480cd04ea01941dc82d7010a367c299806d069a022c05887810d86154484487b10e46036a045c07905ae0214001844b08e9017e03c85f507de017a03bcaa700f201dc30b80c3000601941dc81dd08120edc36d84b109a61a742ab832480f741e403c407780f2112c024406d80f20a1413a838680d301e4001807a809301e4162800318f2359412587a08007000c63580790006069404e821500f201941dc80250006069468d809d057a0004034861b00923b3c15c87c3011e025417f801b084a0a240a6807706de1ca4393877b0f56036406f82e90db60e8c26a831b0509012603c86bf000701e402484e1085a3f0c0cf807500f20124270842d1f86032c06682b900d20b5c0428ee3225e315c14e85bf016200641bc8657000611a423d867f1d0a129428a875d0045012603c806d00f201a416b808500ca0ee435d808b016a15140a88f2708e6112c0da84e7009234b42488f05078219cc67689ef0512210c17b801b002a00f402781dd18f234f4174859b0ed606242448ec507fa442c20780d31ca602341a640b580d21b6c034808b03ba1aec03c8065077201a41db83d305d216740128299022a1ca4393877b0eaa17ec0f0836f031601242b882f4811701e403486bb0b3a01941dc808b0176137c27c84b9019e0f4c35084cb103e21246ba80e102fa0d6407c80b500723c4a045c07900d215140a8844b011502ee03c806901d602ec2b840eb80d20ba447e40e180f23b3c0c4879d0ae2054445a40df88aa11f46b8845881b313e425c8e470a05032e03c80690196107206bcd6301a61bcc377892481a7249c37a893c819b033403c40cf804a05dc641865f09f1032e13a834c80d301e40348569019602740d2817b1bcd032e03c80cb019e))) (q (q (ReplayFast.packedGroup 6 0x1c9c67a877b0f560e841b78fe3003626c419083048037002400186e10d760c8415940118026141a007c01b0021000e005800f004e023c00183610dc2042c04c40278dc202c4007c009004e000c129800501560f4406e818711561a8404983d700560a3c0078998804f00d4045802700161b840338053002100d6019802780120374055828f0016023c05583d10006094c516800f9a4e1ca2001c0510016009c37080c7001e00d40f881f7000500d6013800f0016035c0f7887e805b00240a7811b1c0d009e01680330036004437080668023002402380ab006600340258403010a037c04b8f6f054a283a007c00b0dc2004401381eb001d009e004800b002201dc05586e1004e07940438e07018e0b6a013c03300160044029801b8012062c0068403010a01cc06f87e280231b84008801b1946034c370801b0d5e004200dc0110002012c335800b00a6011c01a80e301d6340c035809b06d60432008c0110002012c055800b00a6011c0068097010a0a940e340118dc2004406380da8023002c3708027003600cc01c81f1018e004201cc00900a202ac002865307a2226445583990d3e1a8444680ed053e12e2019c027005b014c005402780120014258802101be00b4020401b8036002402883650156001400586e1016202bc068865303ee07d41da8045004e226c190825900260aca00dc3650dc2006c05740278dc201d445888bd0dca22fa00dc009000a002c370809d076a025c00d801d050e0c3421480751ea2053470386531139003e1b28ffa80171b84005800f004e000406f80330086002c06f800f0186009c01180010dc200cc41c803902e62044055883103e60f444174039815a1b0c05940338186017c6528101206d009e06f800b0dc200240028027017e381c8954027801215c40a8883080470024258400f8012003c25c80ab0526002c370883300b201d2007c0ab001e02dc01380330046137a013c00f0002140c00586e100b201d42c986c310ba328c3648c6f0505003e00580ab0d3a003c14987d5010a00e42d780590159003e34e800b000a009c00780df005600b468085af00b21552007c0ab0dc2003a013c0010d3a002c055805100b200840138055014210e202ac0551ae10166024801d01e1015601080ab0f5a1cac692400b80a2002c40e86e1018d014600480dc8047155c122400b8012002c14480ab029e008c0498a2d0e5233d43bd80510972015405280a880ab0024011800b0512053c516872919ea014425c809309aa10d2028c00901560a7c11082b28047053c05583d100460a940404023801200140118189030e021c0a7800b051202ac0468425021e0dbc7e4877b0e5228b2011c009000a008c06681870312021c05a808c80471a8400486e100ea0cf2005c009001a011c14480050dc20144011800100160152028c289000a01440a7800b0042010600486e10082003424a80850806373c2668727137e1eac34e8501006600d4071845c80a30024006804705120144000805581b203dc04284030e9e2cca028c00901561b8402080dd07a2229c01080b0808300240108150804700240108570801700240008188801310b4004802300821b8400580750ad6018402980b100ce211a005c00b004601043708051090208e2028c00b00a2016402a821080b3008c2c74055808202ac1e8800900461b8403a86c31252034442e40518736002401180410dc201d45bd805109ba0152008c0110bc21bcc376894080ab02ac020806109023eac6d18dd70a16025468588f911de1bb410940518082008c005830f0a9a01e42b686c3090224b448b80c5117d00462f089290dca249a005c0090046010437080750aba136c000804b00c210b4055805300da004400584a90d25008e21680cd00821b842e281210045010e41c86e90dda1b9441a882f0e0220da011c0c70045010600480410156010c202808909f200048068293002e30fc1e6812300e9010e00480430002047c21680e700870edc020c04100c2072402940418392120421680050012010402a811e808304842ae80431aad008e06d83c71946034a004c023001215a4063400987360024011848104d2031a004c0510a1e053c055806109ba008c0cb8d9f00b20d74685840f0512335c51680410e521c9403e83870eb6358418d800880c3008400340518902008c08480c68047008c0e48051000a15a4240813a80a3008c0e480ab079e003402980b1108d008e01180c9017a008e011856b076d008e0288431209e008c36d839b0b1a120403f40518d621b6c05580a7004601441e886b30d6203bc3b688470192014a028c0c30d6210c400680a31342147424a812109b6018424c805081df02ac1e880c3014e1ac435580ef045e211c36b800100a503be05380230d6202c4064c001042102f60648494814f1aac35880c301921b5c288856b00ce383405580b1014e003404a8d0b00a6209a021c0430301029e0588067092a1554835840480ab015405e409f84920da404c40318002012c40380311029014e02980a68133014c04c409580a60252035c06b0771026e08983b8804300841dc4035806a0ee2047c08f0771011e02383b8808b230c0224059885e016201fc03f013d00a604d80288023012c008406180960182005c00b0e9101562128054805b13bc01640ed800a0982073c0cd020d) (ReplayFast.packedGroup 4 0x30c00b80c70ade065c00280110cd619ec37d811100e2027c1258c9f001e0054026804f01061dac2d480650c761274293865301c9004600183c90002030c00b80c7032e02ac01080111ede1c9438e87210f061ca43bd872b02e600942b78cfb0e0e003c33686cf002a007401e804d009e3cf41a4832d081e017412982dd06da07741d4858907060c5c21e85f308c240442d885b301ea01bc29480628023000c7b787270f5605cc00080c3002e031c34d86ff0dee402c2358071000600847b787250e3a009400080c3002e031c2b78c9f001e005401e804d009e1dac2d483fd0c76103c24e84c300b5003e7b7872118aa033406780f90316383c204400b80061b6c00484b10006002c1db856f00420e6c000811f0792004c69987290e4e33d43d58011081e003c1db8021015634cc392871d1a160352008c003023e02ac5978d0b00220a941714011801210bc06e801108d60fdc74280191c6e0c342f285df1c5e1c22008c0111e361412009c0ab07360a24146895100ae0242005c0b900060edc010856f0002047c1cd817307020e44005800f8196015a005c0030012047c05580051a16025401488dd10f6237c0c380130ba1000e00183d10155000e00580030066014c0074003801202ac14780dd00061b8435d869b001600040478a2d0e52)) (q (ReplayFast.packedGroup 3 0xc000800500a602fc0c18e07001602e407e83b68017002c018800380c2000c002800d0b2a00ec0948e0c801b002406f80dd0156342c00687630e4628b2006c00b05ce02aa001c00b0006003401183b7017208442a5802e8007000c0048023023e003400780bb00d203741b7800b03ba34cc3528b82801f000c005811f016a00340668017018e02ac04a8d0b001e0304024801f003a00640708117002200b443e4011801201ec0668421007e03a423285cf09d9003e00580ab1a160a241738e530ec50036006800f011e0eda007c003006e047a005c00b079e02aa005c00909620edc00580b90002084400180210002) (ReplayFast.packedGroup 0 0xc00080070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29124 : (runProg 6 (evenMask 217) (s29124,get4 s29124 0) p29124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h30 h38 h52 h56 h85 h94 h98 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4043 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z828,(R Z6618 u104 104),Z828,Z828⟩,⟨Z1773,(R Z7786 u99 99),Z1773,Z1773⟩,Z2847⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5081,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6854 u99 99),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u108 (R u98 Z2154 98) 108),(R u57 Z3111 57)⟩,⟨⟨(R Z587 u44 44),(R Z5490 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1251,(R Z7229 u99 99),Z1251,Z1251⟩,(R Z2351 u38 38),Z3303⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6214,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u30 Z1504 30),(R Z7459 u99 99),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R Z2537 u97 97),Z3620⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4768 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z911,Z6662,Z911,Z911⟩,⟨(R u101 Z1891 101),(R Z7810 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5131,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1134,(R Z7045 u104 104),Z1134,Z1134⟩,(R u108 Z2252 108),(R u30 Z3174 30)⟩,⟨⟨Z608,(R Z5734 u56 56),Z608,Z608⟩,⟨Z1348,(R (R Z7279 u52 52) u116 116),Z1348,Z1348⟩,Z2382,Z3372⟩,⟨⟨Z749,(R Z6318 u104 104),Z749,Z749⟩,⟨(R u30 Z1524 30),(R (R Z7485 u52 52) u116 116),(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2618 u52 52),Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4836 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R Z6740 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),(R (R Z7849 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z460,Z5190,Z460,Z460⟩,⟨Z1182,Z7115,Z1182,Z1182⟩,(R u108 Z2271 108),Z3211⟩,⟨⟨Z656,(R Z5871 u56 56),Z656,Z656⟩,⟨(R u91 Z1389 91),(R (R Z7362 u99 99) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2433,Z3437⟩,⟨⟨Z773,(R (R Z6388 u52 52) u116 116),Z773,Z773⟩,⟨(R u91 Z1592 91),(R Z7545 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2738 101),Z3775⟩⟩,⟨⟨⟨Z180,Z4906,Z180,Z180⟩,⟨Z1018,(R (R Z6775 u52 52) u116 116),Z1018,Z1018⟩,Z2086,Z2998⟩,⟨⟨(R u27 Z522 27),(R Z5348 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1223 u56 56),(R (R Z7163 u52 52) u116 116),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u101 Z2311 101),Z3264⟩,⟨⟨(R u6 Z680 6),Z6024,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1425 91),(R (R Z7392 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2465,Z3545⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6588 u52 52) u99 99) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1650,(R Z7665 u104 104),Z1650,Z1650⟩,Z2794,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4735 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),(R Z6622 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,(R Z7790 u99 99),Z1788,Z1788⟩,Z2854⟩,⟨⟨Z335,Z5089,Z335,Z335⟩,⟨Z1095,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1095,Z1095⟩,(R u108 (R u98 Z2158 98) 108),(R u121 Z3136 121)⟩,⟨⟨(R Z591 u44 44),(R Z5504 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7259 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2358,Z3314⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6224,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 Z1509 30),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R (R Z2565 u34 34) u52 52),Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4792 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R (R Z6675 u52 52) u116 116),Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z406,(R Z5144 u56 56),Z406,Z406⟩,⟨Z1156,(R Z7060 u104 104),Z1156,Z1156⟩,(R u108 Z2257 108),Z3187⟩,⟨⟨Z612,(R Z5749 u56 56),Z612,Z612⟩,⟨(R Z1358 u94 94),(R (R Z7288 u52 52) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2389,Z3378⟩,⟨⟨Z754,(R (R Z6334 u52 52) u116 116),Z754,Z754⟩,⟨(R u27 Z1559 27),(R (R Z7508 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2644 u99 99) u116 116),Z3743⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4857 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z6748,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1998 101),(R u57 Z2954 57)⟩,⟨⟨Z481,Z5201,Z481,Z481⟩,⟨(R u85 Z1187 85),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2275 108),Z3234⟩,⟨⟨(R Z668 u69 69),(R Z5997 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),(R Z7367 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2438,Z3445⟩,⟨⟨Z777,(R (R Z6478 u52 52) u116 116),Z777,Z777⟩,⟨Z1606,(R (R Z7561 u52 52) u116 116),Z1606,Z1606⟩,(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩,⟨⟨⟨Z190,Z4921,Z190,Z190⟩,⟨Z1032,Z6794,Z1032,Z1032⟩,(R Z2112 u97 97),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),Z5383,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,Z7173,Z1228,Z1228⟩,(R u101 Z2320 101),Z3270⟩,⟨⟨Z684,(R Z6138 u104 104),Z684,Z684⟩,⟨(R u91 Z1429 91),(R (R Z7407 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2473 108),Z3568⟩,⟨⟨Z810,(R Z6606 u104 104),Z810,Z810⟩,⟨(R Z1654 u94 94),(R (R Z7683 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2800,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4753 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z6626 u104 104),Z892,Z892⟩,⟨Z1825,(R Z7794 u99 99),Z1825,Z1825⟩,Z2858⟩,⟨⟨(R Z348 u69 69),(R Z5098 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u30 Z1110 30),(R (R Z6870 u52 52) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2170,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z598 108),(R Z5604 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7263 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2367,Z3319⟩,⟨⟨Z729,(R Z6262 u104 104),Z729,Z729⟩,⟨(R u30 Z1513 30),Z7474,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u98 Z2584 98),Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4806 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,(R (R Z6693 u52 52) u116 116),Z930,Z930⟩,⟨(R u101 Z1939 101),(R (R Z7833 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z429,(R Z5174 u56 56),Z429,Z429⟩,⟨(R Z1170 u21 21),(R (R Z7078 u52 52) u116 116),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2263 108),Z3198⟩,⟨⟨(R Z639 u5 5),(R Z5834 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),Z7301,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2404,Z3385⟩,⟨⟨Z759,Z6355,Z759,Z759⟩,⟨(R u27 Z1570 27),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2706 37),Z3752⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4874 u8 8),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z985,(R Z6756 u104 104),Z985,Z985⟩,(R (R Z2032 u38 38) u56 56),(R u121 Z2975 121)⟩,⟨⟨Z504,Z5215,Z504,Z504⟩,⟨Z1193,(R Z7146 u104 104),Z1193,Z1193⟩,(R u37 Z2284 37),Z3247⟩,⟨⟨Z672,Z6006,Z672,Z672⟩,⟨(R u27 Z1399 27),(R Z7372 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2445,Z3469⟩,⟨⟨Z783,(R (R Z6570 u99 99) u104 104),Z783,Z783⟩,⟨(R u30 Z1621 30),(R Z7654 u99 99),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R (R Z2776 u38 38) u56 56),Z3811⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z5005,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1039 u116 116),Z6823,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z2138 u34 34) u44 44),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z555 91),Z5400,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1237,Z7190,Z1237,Z1237⟩,Z2332,Z3277⟩,⟨⟨(R u30 (R u6 Z688 6) 30),Z6178,(R u30 (R u6 Z688 6) 30),(R u30 (R u6 Z688 6) 30)⟩,⟨(R Z1473 u21 21),(R (R Z7430 u52 52) u116 116),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R Z2485 u104 104),Z3577⟩,⟨⟨Z818,(R Z6610 u104 104),Z818,Z818⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2804,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4761 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R (R Z6657 u52 52) u116 116),Z905,Z905⟩,⟨(R u37 Z1882 37),(R Z7806 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2900⟩,⟨⟨Z384,Z5116,Z384,Z384⟩,⟨(R u30 (R u6 Z1115 6) 30),(R (R Z6879 u52 52) u116 116),(R u30 (R u6 Z1115 6) 30),(R u30 (R u6 Z1115 6) 30)⟩,(R u108 Z2197 108),Z3155⟩,⟨⟨(R u108 Z604 108),(R Z5659 u56 56),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1319 30),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2378,Z3351⟩,⟨⟨Z735,Z6282,Z735,Z735⟩,⟨(R u30 Z1518 30),(R (R Z7479 u52 52) u116 116),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R Z2589 u116 116),Z3696⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4812 u8 8),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z934,(R (R Z6700 u52 52) u116 116),Z934,Z934⟩,⟨(R u37 Z1961 37),(R (R Z7839 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z443 65),(R Z5183 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),(R Z7109 u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2267 108),(R Z3207 u94 94)⟩,⟨⟨(R Z644 u5 5),(R Z5848 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z7316 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2429,Z3403⟩,⟨⟨Z768,Z6378,Z768,Z768⟩,⟨(R u91 Z1585 91),(R Z7541 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2729 101),Z3760⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4898 u8 8) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1001,Z6767,Z1001,Z1001⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u121 Z2979 121)⟩,⟨⟨Z509,Z5322,Z509,Z509⟩,⟨Z1202,(R Z7150 u104 104),Z1202,Z1202⟩,Z2299,Z3259⟩,⟨⟨(R u6 Z676 6),(R (R Z6015 u52 52) u116 116),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1421 91),(R Z7376 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2455,Z3491⟩,⟨⟨Z793,(R Z6578 u99 99),Z793,Z793⟩,⟨Z1640,(R Z7661 u104 104),Z1640,Z1640⟩,Z2780,Z3820⟩⟩,⟨⟨⟨Z300,Z5057,Z300,Z300⟩,⟨(R u85 Z1070 85),(R Z6850 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z2147 108),(R u108 Z3090 108)⟩,⟨⟨Z565,(R Z5414 u56 56),Z565,Z565⟩,⟨Z1244,(R (R Z7198 u52 52) u116 116),Z1244,Z1244⟩,Z2342,Z3294⟩,⟨⟨Z698,(R Z6202 u104 104),Z698,Z698⟩,⟨(R u85 Z1493 85),(R Z7455 u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2516 121),Z3602⟩,⟨⟨Z824,(R (R (R Z6614 u52 52) u104 104) u116 116),Z824,Z824⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7782 u99 99),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R Z2829 u56 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z829,(R Z6619 u104 104),Z829,Z829⟩,⟨Z1775,(R (R (R Z7787 u52 52) u99 99) u116 116),Z1775,Z1775⟩,Z2850⟩,⟨⟨Z331,(R Z5084 u56 56),Z331,Z331⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6855 u99 99),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u108 Z2155 108),(R u57 Z3118 57)⟩,⟨⟨(R Z588 u44 44),Z5492,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1252,(R Z7230 u104 104),Z1252,Z1252⟩,(R Z2353 u38 38),Z3305⟩,⟨⟨(R Z719 u70 70),(R (R Z6218 u52 52) u116 116),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u30 Z1505 30),(R Z7460 u99 99),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2541,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4780 u8 8) u56 56),Z35,Z35⟩,⟨Z913,Z6664,Z913,Z913⟩,⟨(R u101 Z1892 101),(R Z7811 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z5134 u56 56),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z7049 u52 52) u116 116),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u108 Z2253 108),Z3175⟩,⟨⟨(R u108 Z609 108),Z5736,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1354 u94 94),Z7280,(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2383,Z3373⟩,⟨⟨Z751,(R Z6319 u104 104),Z751,Z751⟩,⟨(R u30 Z1525 30),(R Z7503 u99 99),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R Z2619 u52 52),Z3718⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4837 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z6742,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),(R (R Z7850 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z475,Z5191,Z475,Z475⟩,⟨Z1183,(R (R Z7137 u99 99) u104 104),Z1183,Z1183⟩,(R u108 Z2272 108),Z3219⟩,⟨⟨Z660,Z5962,Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z7364 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2434,Z3439⟩,⟨⟨Z774,Z6390,Z774,Z774⟩,⟨(R u91 Z1596 91),(R (R Z7553 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2740 101),Z3780⟩⟩,⟨⟨⟨Z186,Z4910,Z186,Z186⟩,⟨Z1021,Z6781,Z1021,Z1021⟩,(R u121 Z2093 121),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z524 27),(R Z5359 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7167 u52 52) u116 116),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2313 101),Z3265⟩,⟨⟨(R u30 Z681 30),Z6026,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1426 91),(R (R Z7393 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2467 108),Z3546⟩,⟨⟨(R Z803 u8 8),(R Z6590 u99 99),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1651,(R (R Z7674 u52 52) u116 116),Z1651,Z1651⟩,Z2796,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4747 u8 8) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z6623 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1789,(R (R (R Z7791 u52 52) u99 99) u116 116),Z1789,Z1789⟩,Z2855⟩,⟨⟨Z336,Z5090,Z336,Z336⟩,⟨(R u30 Z1106 30),(R Z6860 u104 104),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u98 Z2160 98),(R u121 Z3137 121)⟩,⟨⟨Z593,(R Z5505 u56 56),Z593,Z593⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7260 u99 99),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2361,Z3315⟩,⟨⟨Z724,Z6226,Z724,Z724⟩,⟨(R u30 Z1510 30),(R Z7465 u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u98 Z2573 98),Z3663⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4795 u8 8) u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R (R Z6676 u52 52) u116 116),Z925,Z925⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7815 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z411 1),Z5146,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1158,(R (R Z7064 u52 52) u116 116),Z1158,Z1158⟩,(R u108 Z2258 108),Z3192⟩,⟨⟨Z618,(R Z5785 u56 56),Z618,Z618⟩,⟨(R u27 Z1365 27),(R (R Z7289 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2392,Z3380⟩,⟨⟨Z755,(R (R Z6336 u52 52) u116 116),Z755,Z755⟩,⟨(R u27 Z1564 27),(R (R Z7531 u99 99) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2645 u99 99) u116 116),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4864 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z6749,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1999 101),(R u57 Z2956 57)⟩,⟨⟨Z482,(R Z5204 u56 56),Z482,Z482⟩,⟨(R u85 Z1188 85),(R Z7142 u99 99),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2276,Z3240⟩,⟨⟨(R Z669 u69 69),(R Z5998 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,(R Z7368 u99 99),Z1394,Z1394⟩,Z2439,Z3446⟩,⟨⟨Z778,(R (R Z6480 u52 52) u116 116),Z778,Z778⟩,⟨(R u30 Z1608 30),(R (R Z7562 u52 52) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2753,Z3789⟩⟩,⟨⟨⟨Z191,Z4945,Z191,Z191⟩,⟨Z1036,(R Z6798 u104 104),Z1036,Z1036⟩,Z2117,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z548 91),Z5388,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1230,(R Z7179 u99 99),Z1230,Z1230⟩,(R u101 Z2322 101),Z3271⟩,⟨⟨(R u30 (R u6 Z685 6) 30),(R (R Z6154 u52 52) u116 116),(R u30 (R u6 Z685 6) 30),(R u30 (R u6 Z685 6) 30)⟩,⟨(R u91 Z1430 91),(R Z7426 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u108 Z2474 108),Z3572⟩,⟨⟨Z811,(R Z6607 u104 104),Z811,Z811⟩,⟨(R Z1655 u94 94),(R (R Z7684 u52 52) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2801,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4755 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,(R Z6627 u104 104),Z894,Z894⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z7803 u104 104),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z2887⟩,⟨⟨(R Z349 u69 69),Z5100,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u6 Z1111 6),Z6871,(R u6 Z1111 6),(R u6 Z1111 6)⟩,Z2181,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),(R Z5634 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7264 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2371,Z3321⟩,⟨⟨Z732,(R Z6264 u104 104),Z732,Z732⟩,⟨(R u30 Z1514 30),(R (R Z7475 u52 52) u116 116),(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2585,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4809 u8 8) u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,(R (R Z6694 u52 52) u116 116),Z931,Z931⟩,⟨Z1958,Z7836,Z1958,Z1958⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z5175,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1174 u21 21),(R Z7086 u99 99),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u108 Z2264 108),Z3201⟩,⟨⟨(R Z640 u5 5),(R Z5839 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),(R (R Z7303 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2406,Z3386⟩,⟨⟨Z760,(R Z6366 u99 99),Z760,Z760⟩,⟨(R u27 Z1572 27),(R Z7536 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 Z2708 37),Z3756⟩⟩,⟨⟨⟨Z141,(R (R Z4885 u8 8) u56 56),Z141,Z141⟩,⟨Z989,Z6758,Z989,Z989⟩,(R (R Z2033 u8 8) u38 38),(R u121 Z2976 121)⟩,⟨⟨Z506,Z5221,Z506,Z506⟩,⟨Z1194,(R Z7147 u104 104),Z1194,Z1194⟩,(R u37 Z2285 37),Z3251⟩,⟨⟨(R u6 Z673 6),Z6010,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1400 27),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2449,Z3470⟩,⟨⟨Z784,(R (R Z6571 u99 99) u104 104),Z784,Z784⟩,⟨(R u30 Z1622 30),(R Z7655 u99 99),(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R (R Z2777 u38 38) u56 56),Z3814⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z5010,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1040 u116 116),(R (R Z6825 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z2141 u34 34) u44 44),(R Z3074 u52 52)⟩,⟨⟨(R u91 Z557 91),Z5401,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,(R Z7193 u99 99),Z1238,Z1238⟩,Z2333,Z3280⟩,⟨⟨(R u6 Z689 6),(R Z6198 u99 99),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u85 Z1487 85),Z7431,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2490 57),Z3579⟩,⟨⟨Z819,(R Z6611 u104 104),Z819,Z819⟩,⟨(R u98 Z1752 98),(R (R Z7773 u99 99) u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2805,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4762 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R (R Z6658 u52 52) u116 116),Z906,Z906⟩,⟨(R u37 Z1885 37),(R Z7807 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z385,Z5120,Z385,Z385⟩,⟨(R u85 Z1122 85),(R (R Z6880 u52 52) u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u108 Z2203 108),Z3158⟩,⟨⟨Z605,(R Z5689 u56 56),Z605,Z605⟩,⟨(R u30 Z1324 30),(R Z7269 u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2379,Z3352⟩,⟨⟨Z739,Z6286,Z739,Z739⟩,⟨(R u30 Z1520 30),Z7482,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2594,Z3706⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4826 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z935,Z6702,Z935,Z935⟩,⟨(R u37 Z1962 37),(R (R Z7843 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),(R Z5187 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1178 85),(R Z7110 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2268 108),(R Z3208 u94 94)⟩,⟨⟨Z647,(R Z5849 u56 56),Z647,Z647⟩,⟨(R u91 Z1385 91),(R Z7334 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2430,Z3415⟩,⟨⟨Z770,(R (R Z6385 u52 52) u116 116),Z770,Z770⟩,⟨(R u91 Z1586 91),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4899 u8 8) u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1003,(R Z6770 u99 99),Z1003,Z1003⟩,(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨⟨Z510,(R Z5323 u56 56),Z510,Z510⟩,⟨Z1206,(R Z7151 u104 104),Z1206,Z1206⟩,(R u101 Z2304 101),Z3260⟩,⟨⟨(R u30 Z677 30),(R (R Z6016 u52 52) u116 116),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1422 91),(R (R Z7384 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2460 u44 44),Z3495⟩,⟨⟨Z796,(R Z6579 u99 99),Z796,Z796⟩,⟨Z1641,(R Z7662 u104 104),Z1641,Z1641⟩,Z2784,Z3823⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5075,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u85 Z1073 85),(R Z6851 u99 99),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u98 Z2148 98),(R u108 Z3097 108)⟩,⟨⟨Z567,(R Z5460 u56 56),Z567,Z567⟩,⟨Z1248,(R Z7206 u99 99),Z1248,Z1248⟩,Z2345,Z3295⟩,⟨⟨Z701,(R Z6203 u104 104),Z701,Z701⟩,⟨(R Z1496 u94 94),(R Z7456 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2519 121),Z3603⟩,⟨⟨Z825,(R (R (R Z6615 u52 52) u104 104) u116 116),Z825,Z825⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z7783 u52 52) u99 99) u116 116),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R Z2830 u56 56),(R Z3979 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4183,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,(R Z6620 u104 104),Z830,Z830⟩,⟨Z1786,(R Z7788 u99 99),Z1786,Z1786⟩,Z2852⟩,⟨⟨Z332,Z5086,Z332,Z332⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6857 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u108 Z2156 108),(R u57 Z3124 57)⟩,⟨⟨(R Z589 u44 44),Z5493,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1253,(R (R Z7234 u52 52) u116 116),Z1253,Z1253⟩,(R Z2354 u38 38),Z3311⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z6220 u52 52) u116 116),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u30 Z1507 30),(R Z7462 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2548,Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4784 u8 8),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z918,Z6666,Z918,Z918⟩,⟨(R u101 Z1895 101),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5136,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1148,Z7056,Z1148,Z1148⟩,(R u108 Z2254 108),(R u30 Z3178 30)⟩,⟨⟨(R u108 Z610 108),(R Z5747 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1355 u94 94),(R (R Z7283 u52 52) u116 116),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2386,Z3375⟩,⟨⟨Z752,(R Z6320 u104 104),Z752,Z752⟩,⟨(R u30 Z1526 30),(R Z7504 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R (R Z2641 u99 99) u116 116),Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4838 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R (R Z6744 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),(R (R Z7851 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z478,Z5192,Z478,Z478⟩,⟨Z1184,(R Z7139 u99 99),Z1184,Z1184⟩,(R u108 Z2273 108),Z3221⟩,⟨⟨(R Z665 u69 69),Z5974,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),(R Z7365 u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2435,Z3441⟩,⟨⟨Z775,(R Z6458 u99 99),Z775,Z775⟩,⟨(R u91 Z1597 91),Z7555,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨Z188,Z4914,Z188,Z188⟩,⟨Z1027,(R Z6785 u104 104),Z1027,Z1027⟩,(R u121 Z2096 121),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z528 27),(R Z5369 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7168 u52 52) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2316 101),Z3267⟩,⟨⟨(R u6 Z682 6),Z6114,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u91 Z1427 91),(R (R Z7394 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2468 108),Z3547⟩,⟨⟨Z805,(R Z6596 u99 99),Z805,Z805⟩,⟨Z1652,(R (R Z7678 u52 52) u116 116),Z1652,Z1652⟩,Z2797,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4751 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z6624 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1791,(R (R (R Z7792 u52 52) u99 99) u116 116),Z1791,Z1791⟩,Z2856⟩,⟨⟨Z345,Z5091,Z345,Z345⟩,⟨(R u6 Z1107 6),(R Z6861 u104 104),(R u6 Z1107 6),(R u6 Z1107 6)⟩,(R u98 Z2161 98),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z595 108),(R Z5594 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2362,Z3316⟩,⟨⟨Z726,Z6238,Z726,Z726⟩,⟨(R u30 Z1511 30),(R Z7466 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2574,Z3668⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4801 u8 8),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z927,(R (R Z6690 u52 52) u116 116),Z927,Z927⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7816 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z415 1),(R Z5153 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,(R Z7073 u99 99),Z1167,Z1167⟩,(R u108 Z2260 108),Z3195⟩,⟨⟨Z630,(R Z5813 u56 56),Z630,Z630⟩,⟨(R u27 Z1377 27),(R Z7298 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2395,Z3382⟩,⟨⟨Z757,Z6338,Z757,Z757⟩,⟨(R u27 Z1565 27),(R Z7533 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2700,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4869 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z6752,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨Z484,Z5205,Z484,Z484⟩,⟨(R u85 Z1189 85),(R Z7143 u99 99),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z2278 37),Z3245⟩,⟨⟨(R Z670 u69 69),(R Z5999 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),(R Z7369 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2443,Z3460⟩,⟨⟨Z780,Z6482,Z780,Z780⟩,⟨(R u30 Z1617 30),(R (R Z7563 u52 52) u116 116),(R u30 Z1617 30),(R u30 Z1617 30)⟩,Z2762,Z3792⟩⟩,⟨⟨⟨Z192,Z4949,Z192,Z192⟩,⟨(R Z1037 u116 116),(R (R Z6802 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2124,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z550 91),Z5398,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1234,(R Z7180 u104 104),Z1234,Z1234⟩,Z2325,Z3274⟩,⟨⟨(R u6 Z686 6),(R (R Z6156 u52 52) u116 116),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1446,Z7428,Z1446,Z1446⟩,Z2477,Z3574⟩,⟨⟨Z815,(R Z6608 u104 104),Z815,Z815⟩,⟨(R Z1656 u94 94),(R (R Z7770 u99 99) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2802,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4757 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,(R Z6628 u104 104),Z898,Z898⟩,⟨(R u37 Z1879 37),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2889⟩,⟨⟨(R Z350 u69 69),(R Z5111 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u30 (R u6 Z1112 6) 30),(R (R Z6874 u52 52) u116 116),(R u30 (R u6 Z1112 6) 30),(R u30 (R u6 Z1112 6) 30)⟩,(R Z2193 u44 44),(R u121 Z3149 121)⟩,⟨⟨Z602,(R Z5648 u56 56),Z602,Z602⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7266 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2376,Z3337⟩,⟨⟨Z733,Z6270,Z733,Z733⟩,⟨(R u30 Z1516 30),Z7476,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u98 Z2586 98),Z3691⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4810 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z932,(R (R Z6696 u52 52) u116 116),Z932,Z932⟩,⟨(R u37 Z1959 37),(R (R Z7837 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z5176,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1175 85),(R Z7087 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2265 108),Z3205⟩,⟨⟨(R Z642 u5 5),(R Z5843 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1381 91),(R Z7311 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2424,Z3388⟩,⟨⟨Z765,(R Z6370 u104 104),Z765,Z765⟩,⟨(R u91 Z1580 91),(R Z7537 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2712 37),Z3757⟩⟩,⟨⟨⟨Z149,(R Z4887 u8 8),Z149,Z149⟩,⟨Z995,(R (R Z6760 u52 52) u116 116),Z995,Z995⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u121 Z2977 121)⟩,⟨⟨Z507,(R Z5294 u56 56),Z507,Z507⟩,⟨Z1199,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1199,Z1199⟩,(R u37 Z2290 37),Z3257⟩,⟨⟨(R u30 Z674 30),Z6012,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1402 27),(R Z7374 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2450,Z3472⟩,⟨⟨Z787,(R (R Z6572 u99 99) u104 104),Z787,Z787⟩,⟨Z1626,(R (R (R Z7656 u52 52) u99 99) u116 116),Z1626,Z1626⟩,(R Z2778 u38 38),Z3816⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R Z5038 u56 56),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1041 u116 116),Z6826,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2144 108),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z558 91),(R Z5412 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1241,(R Z7194 u104 104),Z1241,Z1241⟩,Z2335,Z3283⟩,⟨⟨(R u30 Z690 30),(R Z6200 u99 99),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u85 Z1488 85),Z7432,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u57 Z2493 57),Z3596⟩,⟨⟨Z820,(R Z6612 u104 104),Z820,Z820⟩,⟨(R u98 Z1754 98),(R (R Z7774 u99 99) u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2806,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4764 u8 8) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z6659 u52 52) u116 116),Z908,Z908⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z7808 u52 52) u104 104) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2907 u116 116)⟩,⟨⟨Z387,(R Z5123 u56 56),Z387,Z387⟩,⟨(R u85 Z1125 85),Z6881,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2222 u99 99),Z3172⟩,⟨⟨(R u108 Z606 108),(R Z5703 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1331,(R Z7270 u104 104),Z1331,Z1331⟩,Z2380,Z3353⟩,⟨⟨Z742,Z6304,Z742,Z742⟩,⟨(R u30 Z1521 30),(R (R Z7483 u52 52) u116 116),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2613,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4827 u8 8),Z88,Z88⟩,⟨(R u27 Z941 27),Z6706,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),(R (R Z7844 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z455,(R Z5188 u56 56),Z455,Z455⟩,⟨Z1180,Z7113,Z1180,Z1180⟩,(R u108 Z2269 108),(R Z3209 u94 94)⟩,⟨⟨Z650,(R Z5869 u56 56),Z650,Z650⟩,⟨(R u91 Z1387 91),(R Z7335 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2431,Z3432⟩,⟨⟨Z771,(R (R Z6386 u52 52) u116 116),Z771,Z771⟩,⟨(R u91 Z1590 91),(R Z7543 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2734 101),Z3763⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4900 u8 8) u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1006,(R Z6771 u104 104),Z1006,Z1006⟩,(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨⟨Z511,Z5340,Z511,Z511⟩,⟨Z1212,(R (R Z7159 u52 52) u116 116),Z1212,Z1212⟩,(R u101 Z2307 101),Z3262⟩,⟨⟨Z678,Z6018,Z678,Z678⟩,⟨(R u91 Z1423 91),Z7385,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2462 108),Z3508⟩,⟨⟨(R Z798 u8 8),(R Z6582 u99 99),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1642,(R (R (R Z7663 u52 52) u104 104) u116 116),Z1642,Z1642⟩,Z2790,Z3824⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5077,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u85 Z1083 85),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2150,(R Z3100 u116 116)⟩,⟨⟨Z576,Z5481,Z576,Z576⟩,⟨Z1249,(R Z7207 u104 104),Z1249,Z1249⟩,Z2348,Z3298⟩,⟨⟨Z704,(R Z6204 u104 104),Z704,Z704⟩,⟨(R u30 Z1501 30),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨Z826,(R (R (R Z6616 u52 52) u104 104) u116 116),Z826,Z826⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7784 u99 99),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2839,(R Z3999 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4733 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z6621 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1787,(R Z7789 u99 99),Z1787,Z1787⟩,Z2853⟩,⟨⟨Z334,Z5087,Z334,Z334⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6858 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 (R u98 Z2157 98) 108),(R u121 Z3132 121)⟩,⟨⟨(R Z590 u44 44),Z5500,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7257 u99 99) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2355 u38 38),Z3313⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6222,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u30 Z1508 30),(R Z7463 u104 104),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2559,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4788 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R (R Z6674 u52 52) u116 116),Z922,Z922⟩,⟨(R u101 Z1896 101),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5141,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1154,(R Z7059 u99 99),Z1154,Z1154⟩,(R u108 Z2255 108),Z3186⟩,⟨⟨(R u108 Z611 108),(R Z5748 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1356 u94 94),(R (R Z7287 u52 52) u116 116),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2388,Z3376⟩,⟨⟨Z753,(R (R Z6333 u52 52) u116 116),Z753,Z753⟩,⟨(R u27 Z1558 27),Z7506,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2642 u116 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4855 u8 8) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z970 91),Z6745,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨⟨Z480,Z5197,Z480,Z480⟩,⟨(R u85 Z1186 85),(R Z7140 u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2274 108),Z3231⟩,⟨⟨(R Z666 u69 69),(R Z5994 u99 99),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2437,Z3443⟩,⟨⟨Z776,(R Z6464 u104 104),Z776,Z776⟩,⟨(R u91 Z1598 91),(R (R Z7557 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩,⟨⟨⟨Z189,(R Z4917 u56 56),Z189,Z189⟩,⟨Z1029,(R (R Z6789 u52 52) u116 116),Z1029,Z1029⟩,(R u121 Z2106 121),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z531 27),Z5371,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7169 u52 52) u116 116),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2317 101),Z3268⟩,⟨⟨(R u30 Z683 30),(R Z6136 u99 99),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1428 91),(R Z7403 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2471,Z3550⟩,⟨⟨Z806,(R Z6605 u104 104),Z806,Z806⟩,⟨(R Z1653 u94 94),(R (R Z7682 u52 52) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2799,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4752 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R Z6625 u104 104),Z883,Z883⟩,⟨Z1818,(R (R (R Z7793 u52 52) u99 99) u116 116),Z1818,Z1818⟩,Z2857⟩,⟨⟨(R Z347 u69 69),Z5095,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u30 (R u6 Z1109 6) 30),(R Z6862 u104 104),(R u30 (R u6 Z1109 6) 30),(R u30 (R u6 Z1109 6) 30)⟩,(R u98 Z2163 98),(R u121 Z3142 121)⟩,⟨⟨Z596,Z5596,Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7262 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2365,Z3317⟩,⟨⟨Z728,(R Z6258 u99 99),Z728,Z728⟩,⟨(R u30 Z1512 30),(R Z7467 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u98 Z2577 98),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4802 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R (R Z6692 u52 52) u116 116),Z928,Z928⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7817 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z417 1),(R Z5168 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1168,(R Z7074 u104 104),Z1168,Z1168⟩,(R u108 Z2261 108),Z3196⟩,⟨⟨Z634,(R Z5819 u56 56),Z634,Z634⟩,⟨(R u91 Z1378 91),(R Z7299 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2401,Z3384⟩,⟨⟨Z758,Z6342,Z758,Z758⟩,⟨(R u27 Z1566 27),(R Z7534 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2703 37),Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4872 u8 8) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),(R Z6755 u99 99),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2009 u99 99) u104 104),(R u121 Z2974 121)⟩,⟨⟨Z485,Z5214,Z485,Z485⟩,⟨(R u85 Z1190 85),(R Z7144 u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u37 Z2281 37),Z3246⟩,⟨⟨Z671,(R Z6000 u104 104),Z671,Z671⟩,⟨(R u27 Z1398 27),(R Z7371 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2444,Z3463⟩,⟨⟨Z781,(R (R Z6569 u99 99) u104 104),Z781,Z781⟩,⟨(R u30 Z1620 30),(R (R Z7652 u99 99) u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2774 u38 38) u56 56),Z3810⟩⟩,⟨⟨⟨Z193,(R Z4962 u56 56),Z193,Z193⟩,⟨(R Z1038 u116 116),(R Z6821 u104 104),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2136,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z554 91),(R Z5399 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1235,Z7182,Z1235,Z1235⟩,Z2329,Z3276⟩,⟨⟨(R u30 Z687 30),Z6158,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1447,Z7429,Z1447,Z1447⟩,(R u108 Z2480 108),Z3575⟩,⟨⟨Z817,(R Z6609 u104 104),Z817,Z817⟩,⟨(R Z1658 u94 94),(R (R Z7771 u99 99) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2803,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4759 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z6654,Z904,Z904⟩,⟨(R u37 Z1880 37),(R Z7805 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2894⟩,⟨⟨(R Z352 u69 69),Z5115,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u6 Z1114 6),(R (R Z6878 u52 52) u116 116),(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R Z2194 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z603,(R Z5649 u56 56),Z603,Z603⟩,⟨Z1307,(R Z7267 u104 104),Z1307,Z1307⟩,Z2377,Z3341⟩,⟨⟨Z734,(R (R Z6278 u52 52) u116 116),Z734,Z734⟩,⟨(R u30 Z1517 30),Z7478,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u98 Z2587 98),Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4811 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R Z6698 u52 52) u116 116),Z933,Z933⟩,⟨(R u37 Z1960 37),(R (R Z7838 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z441 65),Z5177,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1176 85),(R (R Z7091 u52 52) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2266 108),(R Z3206 u94 94)⟩,⟨⟨(R Z643 u5 5),(R Z5847 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),(R Z7312 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2427,Z3390⟩,⟨⟨Z766,(R Z6372 u104 104),Z766,Z766⟩,⟨(R u91 Z1584 91),(R Z7540 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2714 37),Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z4894 u8 8) u56 56),Z161,Z161⟩,⟨Z1000,Z6761,Z1000,Z1000⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2978 121)⟩,⟨⟨Z508,Z5314,Z508,Z508⟩,⟨Z1201,(R Z7149 u104 104),Z1201,Z1201⟩,(R u37 Z2291 37),Z3258⟩,⟨⟨Z675,(R (R Z6014 u52 52) u116 116),Z675,Z675⟩,⟨(R u27 Z1404 27),(R Z7375 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2451,Z3489⟩,⟨⟨Z790,(R Z6577 u99 99),Z790,Z790⟩,⟨Z1631,(R Z7657 u99 99),Z1631,Z1631⟩,(R (R Z2779 u38 38) u56 56),Z3817⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R Z5053 u56 56),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u85 Z1069 85),(R (R Z6848 u99 99) u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u108 (R u98 Z2145 98) 108),(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z560,(R Z5413 u56 56),Z560,Z560⟩,⟨Z1243,Z7196,Z1243,Z1243⟩,Z2341,Z3292⟩,⟨⟨(R u30 (R u6 Z691 6) 30),(R Z6201 u104 104),(R u30 (R u6 Z691 6) 30),(R u30 (R u6 Z691 6) 30)⟩,⟨Z1489,(R (R Z7453 u99 99) u104 104),Z1489,Z1489⟩,(R u57 Z2499 57),Z3598⟩,⟨⟨Z823,(R (R (R Z6613 u52 52) u104 104) u116 116),Z823,Z823⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z7775 u99 99) u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2827 u56 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4766 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z6660 u52 52) u116 116),Z909,Z909⟩,⟨(R u101 Z1889 101),(R Z7809 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z396,Z5125,Z396,Z396⟩,⟨(R u85 Z1128 85),(R Z7044 u99 99),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 Z2251 108),(R u30 Z3173 30)⟩,⟨⟨(R u108 Z607 108),(R Z5704 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1347,(R Z7271 u104 104),Z1347,Z1347⟩,Z2381,Z3359⟩,⟨⟨Z747,(R Z6317 u104 104),Z747,Z747⟩,⟨(R u30 Z1523 30),(R (R Z7484 u52 52) u116 116),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R Z2616 u52 52),Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4834 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),(R Z6739 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R (R Z7845 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z459,(R Z5189 u56 56),Z459,Z459⟩,⟨Z1181,(R (R Z7114 u52 52) u116 116),Z1181,Z1181⟩,(R u108 Z2270 108),(R Z3210 u94 94)⟩,⟨⟨Z654,(R Z5870 u56 56),Z654,Z654⟩,⟨(R u91 Z1388 91),(R (R Z7339 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2432,Z3433⟩,⟨⟨Z772,(R (R Z6387 u52 52) u116 116),Z772,Z772⟩,⟨(R u91 Z1591 91),(R Z7544 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3764⟩⟩,⟨⟨⟨Z174,Z4905,Z174,Z174⟩,⟨(R Z1011 u52 52),Z6773,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),Z5345,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z7160,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z2310 101),Z3263⟩,⟨⟨(R u30 (R u6 Z679 6) 30),Z6022,(R u30 (R u6 Z679 6) 30),(R u30 (R u6 Z679 6) 30)⟩,⟨(R u91 Z1424 91),(R (R Z7388 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2464,Z3539⟩,⟨⟨(R Z799 u8 8),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1649,(R Z7664 u104 104),Z1649,Z1649⟩,Z2792,Z3830⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5079,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6853 u99 99),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u98 Z2152 98),(R u57 Z3106 57)⟩,⟨⟨Z582,Z5487,Z582,Z582⟩,⟨Z1250,(R (R Z7211 u52 52) u116 116),Z1250,Z1250⟩,(R Z2350 u38 38),Z3301⟩,⟨⟨Z710,Z6210,Z710,Z710⟩,⟨(R u30 Z1503 30),(R Z7458 u99 99),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨Z827,(R Z6617 u104 104),Z827,Z827⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7785 u99 99),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2841,(R (R Z4035 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29124 ok29124)
